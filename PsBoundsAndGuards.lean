module

public import PsStep3Derivations

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace YuTong.Presburger.PsDerivations
namespace Fourth

abbrev leF {n : ℕ} (a b : Term n) := Original.less a (.succ b)

theorem lt_le {n : ℕ} {Δ : List (S n)} {a b c : Term n}
    (h : Third.Holds Δ (Original.less a b)) (j : Third.Holds Δ (leF b c)) :
    Third.Holds Δ (Original.less a c) := by
  have hd := Local.mp (.known (iff_forward (less_upper_successor b c))) j
  apply hd.orElim
  · exact (h.push _).lessTransport (.known (PsCalculus.term_reflexivity _ _)) (Local.here _)
  · exact (h.push _).lessTrans (Local.here _)

theorem le_lt {n : ℕ} {Δ : List (S n)} {a b c : Term n}
    (h : Third.Holds Δ (leF a b)) (j : Third.Holds Δ (Original.less b c)) :
    Third.Holds Δ (Original.less a c) := by
  have hd := Local.mp (.known (iff_forward (less_upper_successor a b))) h
  apply hd.orElim
  · exact (j.push _).lessTransport (Local.here _).eqSymm (.known (PsCalculus.term_reflexivity _ _))
  · exact (Local.here _).lessTrans (j.push _)

theorem le_trans_local {n : ℕ} {Δ : List (S n)} {a b c : Term n}
    (h : Third.Holds Δ (leF a b)) (j : Third.Holds Δ (leF b c)) :
    Third.Holds Δ (leF a c) :=
  lt_le h (Local.mp (.known (iff_backward (less_successor_successor b (.succ c)))) j)

theorem le_total {n : ℕ} (a b : Term n) : Ps (.disj (leF a b) (leF b a)) := by
  apply Local.close
  have hd : Third.Holds [] (.disj (Original.less a b) (.neg (Original.less a b))) :=
    .known (excluded_middle _ _)
  apply hd.orElim
  · exact (Local.mp (.known (iff_backward (less_upper_successor a b))) (Local.here _).orRight).orLeft
  · exact (Local.mp (.known (iff_forward (not_less_upper_successor a b))) (Local.here _)).orRight

abbrev Extends {n : ℕ} (Δ Ξ : List (S n)) := ∀ A ∈ Δ, A ∈ Ξ

/-- Finite extremum selection by disjunction elimination inside the calculus. -/
theorem pick {α : Type} {n : ℕ} (r : α → α → S n)
    (hr : ∀ a, Ps (r a a)) (ht : ∀ a b, Ps (.disj (r a b) (r b a)))
    (hs : ∀ {Δ : List (S n)} {a b c}, Third.Holds Δ (r a b) →
      Third.Holds Δ (r b c) → Third.Holds Δ (r a c))
    (a : α) (tail : List α) (Δ : List (S n)) (G : S n)
    (consume : ∀ Ξ, Extends Δ Ξ → ∀ t ∈ a :: tail,
      (∀ v ∈ a :: tail, Third.Holds Ξ (r t v)) → Third.Holds Ξ G) :
    Third.Holds Δ G := by
  induction tail generalizing a Δ with
  | nil =>
    apply consume Δ (fun _ h => h) a List.mem_cons_self
    intro v hv
    have he : v = a := List.mem_singleton.mp hv
    subst v
    exact .known (hr a)
  | cons b tail ih =>
    apply ih (a := b) (Δ := Δ)
    intro Ξ he t ht' hall
    have hd : Third.Holds Ξ (.disj (r a t) (r t a)) := .known (ht a t)
    apply hd.orElim
    · apply consume (r a t :: Ξ) (fun A hA => List.mem_cons_of_mem _ (he A hA)) a List.mem_cons_self
      intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · subst v
        exact .known (hr a)
      · exact hs (Local.here _) ((hall v mem).push _)
    · apply consume (r t a :: Ξ) (fun A hA => List.mem_cons_of_mem _ (he A hA)) t (List.mem_cons_of_mem _ ht')
      intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · subst v
        exact Local.here _
      · exact (hall v mem).push _

abbrev cmp {n : ℕ} (lower : Bool) (a b : Term n) :=
  Third.guardF (Yasuhara.Step4.comparison lower a b)

theorem cmpRefl {n : ℕ} (lower : Bool) (a : Term n) : Ps (cmp lower a a) := by
  cases lower <;> exact less_successor (Yasuhara.Step2.lift a)

theorem cmpTotal {n : ℕ} (lower : Bool) (a b : Term n) :
    Ps (.disj (cmp lower a b) (cmp lower b a)) := by
  cases lower with
  | false => exact le_total (Yasuhara.Step2.lift a) (Yasuhara.Step2.lift b)
  | true => exact le_total (Yasuhara.Step2.lift b) (Yasuhara.Step2.lift a)

theorem cmpTrans {n : ℕ} (lower : Bool) {Δ : List (S (n+1))} {a b c : Term n}
    (h : Third.Holds Δ (cmp lower a b)) (j : Third.Holds Δ (cmp lower b c)) :
    Third.Holds Δ (cmp lower a c) := by
  cases lower with
  | false => exact le_trans_local h j
  | true => exact le_trans_local j h

def bound {n : ℕ} (lower : Bool) (b : Yasuhara.Step3.Bounds n) (t : Term n) : S (n+1) :=
  if lower then Third.lo b t else Third.up b t

def selected {n : ℕ} (Δ : List (S (n+1))) (lower : Bool)
    (b : Yasuhara.Step3.Bounds n) (s : Yasuhara.Step4.Selection n) : Prop :=
  (∀ g ∈ s.guards, Third.Holds Δ (Third.guardF g)) ∧
  ∀ t ∈ Yasuhara.Step4.targets s.target, Third.Holds Δ (bound lower b t)

theorem weakenSelected {n : ℕ} {Δ Ξ : List (S (n+1))} {lower : Bool}
    {b : Yasuhara.Step3.Bounds n} {s : Yasuhara.Step4.Selection n}
    (e : Extends Δ Ξ) (h : selected Δ lower b s) : selected Ξ lower b s :=
  ⟨fun g hg => Local.weaken e (h.1 g hg), fun t ht => Local.weaken e (h.2 t ht)⟩

theorem chooseSelection {n : ℕ} (lower : Bool) (b : Yasuhara.Step3.Bounds n)
    (ts : List (Term n)) (Δ : List (S (n+1))) (G : S (n+1))
    (hb : ∀ t ∈ ts, Third.Holds Δ (bound lower b t))
    (consume : ∀ Ξ, Extends Δ Ξ → ∀ s ∈ Yasuhara.Step4.select lower ts,
      selected Ξ lower b s → Third.Holds Ξ G) : Third.Holds Δ G := by
  cases ts with
  | nil =>
    apply consume Δ (fun _ h => h) ⟨[], none⟩ List.mem_cons_self
    simp [selected, Yasuhara.Step4.targets]
  | cons a ts =>
    apply pick (cmp lower) (cmpRefl lower) (cmpTotal lower) (fun h j => cmpTrans lower h j) a ts Δ G
    intro Ξ e t ht hall
    apply consume Ξ e _ (Yasuhara.Step4.candidate_mem lower (a :: ts) t ht)
    constructor
    · intro g hg
      change g ∈ (a :: ts).map (Yasuhara.Step4.comparison lower t) at hg
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
      exact hall v hv
    · intro v hv
      have he : v = t := List.mem_singleton.mp hv
      subst v
      exact Local.weaken e (hb t ht)

theorem recoverBounds {n : ℕ} (lower : Bool) (b : Yasuhara.Step3.Bounds n)
    (ts : List (Term n)) (Δ : List (S (n+1))) (s : Yasuhara.Step4.Selection n)
    (hs : s ∈ Yasuhara.Step4.select lower ts) (h : selected Δ lower b s) :
    ∀ t ∈ ts, Third.Holds Δ (bound lower b t) := by
  cases ts with
  | nil => simp
  | cons a ts =>
    change s ∈ (a :: ts).map (Yasuhara.Step4.candidate lower (a :: ts)) at hs
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
    intro t ht
    have hc : Third.Holds Δ (cmp lower v t) :=
      h.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hb : Third.Holds Δ (bound lower b v) := h.2 _ List.mem_cons_self
    cases lower with
    | false => exact lt_le hb hc
    | true => exact le_lt hc hb

abbrev atoms {n : ℕ} (c : Yasuhara.Step4.Clause n) :=
  (Yasuhara.Step4.renderClause c).map Yasuhara.Step2.NormalAtom.render

theorem made {n : ℕ} (Δ : List (S (n+1))) (c : Yasuhara.Step3.Clause n)
    (u l : Yasuhara.Step4.Selection n) :
    Third.Holds Δ (clauseFormula (atoms (Yasuhara.Step4.makeClause c u l))) ↔
    (∀ g ∈ c.guards, Third.Holds Δ (Third.guardF g)) ∧
    selected Δ false c.bounds u ∧ selected Δ true c.bounds l ∧
    Third.Holds Δ (Third.inputF (Yasuhara.Step3.renderConstraint c.congruence)) := by
  change Third.Holds Δ (Third.inputF (Yasuhara.Step3.renderClause
    (Yasuhara.Step4.toStep3 (Yasuhara.Step4.makeClause c u l)))) ↔ _
  rw [Third.outHolds]
  simp only [Yasuhara.Step4.toStep3, Yasuhara.Step4.makeClause, Third.bounds,
    Third.appendedAll, selected, bound, Bool.false_eq_true, ite_false, ite_true,
    Third.up, Third.lo, Third.valTerm]
  tauto

theorem clauseProof {n : ℕ} (c : Yasuhara.Step3.Clause n) :
    Ps (.iff (Third.inputF (Yasuhara.Step3.renderClause c))
      (dnfFormula ((Yasuhara.Step4.clause c).map atoms))) := by
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    obtain ⟨hg, ⟨hu, hl⟩, hc⟩ := (Third.outHolds Δ c).mp h
    apply chooseSelection false c.bounds c.bounds.uppers Δ _ hu
    intro Ξ e u hmu hsu
    apply chooseSelection true c.bounds c.bounds.lowers Ξ _ (fun t ht => Local.weaken e (hl t ht))
    intro Ω j l hml hsl
    have hm := (Yasuhara.Step4.mem_clause c (Yasuhara.Step4.makeClause c u l)).mpr
      ⟨u, hmu, l, hml, rfl⟩
    apply Local.dnfIntro (List.mem_map.mpr ⟨_, hm, rfl⟩)
    exact (made Ω c u l).mpr ⟨fun g hmem => Local.weaken j (Local.weaken e (hg g hmem)),
      weakenSelected j hsu, hsl, Local.weaken j (Local.weaken e hc)⟩
  · intro h
    apply h.dnfCases
    intro xs hxs
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨u, hu, l, hl, rfl⟩ := (Yasuhara.Step4.mem_clause c d).mp hd
    obtain ⟨hg, hsu, hsl, hc⟩ := (made _ c u l).mp
      (Local.here (Δ := Δ) (clauseFormula (atoms (Yasuhara.Step4.makeClause c u l))))
    exact (Third.outHolds _ c).mpr ⟨hg, ⟨recoverBounds false _ _ _ u hu hsu,
      recoverBounds true _ _ _ l hl hsl⟩, hc⟩

theorem renderMap {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    Yasuhara.Step2.render (Yasuhara.Step4.render d) = d.map atoms := by
  simp only [Yasuhara.Step2.render, Yasuhara.Step4.render, List.map_map, Function.comp_def]

theorem stage {n : ℕ} (d : Yasuhara.Step3.DNF n) :
    Ps (.iff (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step3.render d)))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step4.render (Yasuhara.Step4.step4 d))))) := by
  rw [renderMap]
  induction d with
  | nil => exact iff_refl _ _
  | cons c d ih =>
    change Ps (.iff (.disj (Third.inputF (Yasuhara.Step3.renderClause c))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step3.render d))))
      (dnfFormula (((Yasuhara.Step4.clause c) ++ Yasuhara.Step4.step4 d).map atoms)))
    rw [List.map_append]
    exact iff_trans (or_congr (clauseProof c) ih) (iff_symm (dnf_append _ _ _))

theorem firstFour {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (Original.expand (ComputabilityFoundation.qfToCore q))
      (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step4.render (Yasuhara.Step4.firstFour q))))) :=
  iff_trans (Third.firstThree q) (stage _)

theorem contextProof {m n : ℕ} (c : Context m (n+1)) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (ComputabilityFoundation.qfToCore q)))
      (Original.expand (c.plug (Yasuhara.Step9.render
        (Yasuhara.Step2.render (Yasuhara.Step4.render (Yasuhara.Step4.firstFour q))))))) := by
  apply context_congr
  rw [← dnfFormula_render]
  exact firstFour q

theorem existentialCertificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step4.render (Yasuhara.Step4.firstFour q)))))) c = true :=
  certificate_of_derivation (ex_congr (firstFour q))

end Fourth

namespace Fifth

theorem liftGuard {n : ℕ} (g : Yasuhara.PositiveAtom n) :
    PsLogic.liftFormula (atomFormula g) = Third.guardF g := by
  cases g with
  | lt a b => exact lift_less a b
  | cong k _ a b => exact lift_congruent k a b

theorem liftedGuards {n : ℕ} (Δ : List (S (n+1))) (gs : Yasuhara.Clause n) :
    Third.Holds Δ (PsLogic.liftFormula (clauseFormula gs)) ↔
    ∀ g ∈ gs, Third.Holds Δ (Third.guardF g) := by
  induction gs with
  | nil =>
    constructor
    · intro _ g hg
      cases hg
    · intro _
      exact Local.known (PsCalculus.term_reflexivity PsCalculus.PsTheory (Term.zero : Term (n+1)))
  | cons a gs ih =>
    change Third.Holds Δ (.conj (PsLogic.liftFormula (atomFormula a))
      (PsLogic.liftFormula (clauseFormula gs))) ↔ _
    rw [Third.holdsAnd, liftGuard, ih]
    simp only [List.forall_mem_cons]

abbrev bodyF {n : ℕ} (c : Yasuhara.Step4.Clause n) :=
  clauseFormula (Fourth.atoms (Yasuhara.Step5.Body.ofClause c).toStep4)

theorem clauseSplit {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    Ps (.iff (clauseFormula (Fourth.atoms c))
      (.conj (PsLogic.liftFormula (clauseFormula c.guards)) (bodyF c))) := by
  apply Third.closeEquiv
  intro Δ
  change Third.Holds Δ (Third.inputF (Yasuhara.Step3.renderClause (Yasuhara.Step4.toStep3 c))) ↔ _
  rw [Third.outHolds, Third.holdsAnd, liftedGuards]
  change _ ↔ _ ∧ Third.Holds Δ (Third.inputF (Yasuhara.Step3.renderClause
    (Yasuhara.Step4.toStep3 (Yasuhara.Step5.Body.ofClause c).toStep4)))
  rw [Third.outHolds]
  constructor
  · rintro ⟨hg, hb, hc⟩
    exact ⟨hg, (fun g hg' => by cases hg'), hb, hc⟩
  · rintro ⟨hg, _, hb, hc⟩
    exact ⟨hg, hb, hc⟩

theorem branchProof {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    Ps (.iff (.ex (clauseFormula (Fourth.atoms c)))
      (Original.expand (Yasuhara.Step5.Branch.ofClause c).render)) := by
  change Ps (.iff (.ex (clauseFormula (Fourth.atoms c)))
    (.conj (Original.expand (Yasuhara.Step5.guardsFormula c.guards))
      (.ex (Original.expand (Yasuhara.Step5.guardsFormula
        (Fourth.atoms (Yasuhara.Step5.Body.ofClause c).toStep4))))))
  simp only [← clauseFormula_render]
  exact iff_trans (ex_congr (clauseSplit c)) (exists_guard _ _ _)

theorem emptyBody {n : ℕ} (c : Yasuhara.Step4.Clause n)
    (he : (Yasuhara.Step5.Body.ofClause c).hasConstraints = false) :
    bodyF c = Original.Syntax.eq .zero .zero := by
  rcases c with ⟨g, k, hk, r, u, l, co⟩
  obtain ⟨hu, hl, hc⟩ := (Yasuhara.Step5.Body.hasConstraints_false_iff _).mp he
  change u = none at hu
  change l = none at hl
  change co = none at hc
  subst u
  subst l
  subst co
  rfl

theorem independentProof {n : ℕ} (c : Yasuhara.Step4.Clause n)
    (he : (Yasuhara.Step5.Body.ofClause c).hasConstraints = false) :
    Ps (.iff (.ex (clauseFormula (Fourth.atoms c))) (clauseFormula c.guards)) := by
  apply iff_trans (iff_trans (ex_congr (clauseSplit c)) (exists_guard _ _ _))
  have hx : Ps (Original.Syntax.ex (bodyF c)) := by
    rw [emptyBody c he]
    exact PsCalculus.provable_mp
      (iff_backward (exists_vacuous PsCalculus.PsTheory (Original.Syntax.eq (Term.zero : Term n) .zero)))
      (PsCalculus.term_reflexivity _ .zero)
  apply Third.closeEquiv
  intro Δ
  exact ⟨fun h => h.andLeft, fun h => h.andIntro (.known hx)⟩

/-- Group the head disjunct with whichever output list receives its clause. -/
theorem groupPending {n : ℕ} (A B C : S n) :
    Ps (.iff (.disj A (.disj B C)) (.disj (.disj A B) C)) := by
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    apply h.orElim (Local.here A).orLeft.orLeft
    apply (Local.here (.disj B C)).orElim
    · exact (Local.here B).orRight.orLeft
    · exact (Local.here C).orRight
  · intro h
    apply h.orElim
    · apply (Local.here (.disj A B)).orElim
      · exact (Local.here A).orLeft
      · exact (Local.here B).orLeft.orRight
    · exact (Local.here C).orRight.orRight

theorem groupIndependent {n : ℕ} (A B C : S n) :
    Ps (.iff (.disj A (.disj B C)) (.disj B (.disj A C))) := by
  apply Third.closeEquiv
  intro Δ
  constructor <;> intro h
  · apply h.orElim (Local.here A).orLeft.orRight
    apply (Local.here (.disj B C)).orElim
    · exact (Local.here B).orLeft
    · exact (Local.here C).orRight.orRight
  · apply h.orElim (Local.here B).orLeft.orRight
    apply (Local.here (.disj A C)).orElim
    · exact (Local.here A).orLeft
    · exact (Local.here C).orRight.orRight

theorem stageMap {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    Ps (.iff (.ex (dnfFormula (d.map Fourth.atoms))) (Original.expand (Yasuhara.Step5.step5 d).render)) := by
  induction d with
  | nil =>
    exact iff_trans (exists_vacuous _ (Solver.bot : S n)) (iff_symm (Third.botOr _))
  | cons c d ih =>
    change Ps (.iff (.ex (.disj (clauseFormula (Fourth.atoms c))
      (dnfFormula (d.map Fourth.atoms)))) _)
    apply iff_trans (exists_disjunction _ _ _)
    let P := Original.expand (Yasuhara.Step5.pendingFormula (Yasuhara.Step5.step5 d).pending)
    let I := Original.expand (Yasuhara.Step5.independentFormula (Yasuhara.Step5.step5 d).independent)
    change Ps (.iff (.ex (dnfFormula (d.map Fourth.atoms))) (.disj P I)) at ih
    cases he : (Yasuhara.Step5.Body.ofClause c).hasConstraints with
    | false =>
      apply iff_trans (or_congr (independentProof c he) ih)
      have h := groupIndependent (clauseFormula c.guards) P I
      simpa only [clauseFormula_render, P, I, Yasuhara.Step5.step5, Yasuhara.Step5.Output.render,
        List.filterMap_cons, Yasuhara.Step5.pendingOf, Yasuhara.Step5.independentOf,
        he, Bool.false_eq_true, ite_false, Yasuhara.Step5.independentFormula, Original.expand] using h
    | true =>
      apply iff_trans (or_congr (branchProof c) ih)
      simpa only [P, I, Yasuhara.Step5.step5, Yasuhara.Step5.Output.render,
        List.filterMap_cons, Yasuhara.Step5.pendingOf, Yasuhara.Step5.independentOf,
        he, ite_true, Yasuhara.Step5.pendingFormula, Original.expand] using
        groupPending (Original.expand (Yasuhara.Step5.Branch.ofClause c).render) P I

theorem stage {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    Ps (.iff (.ex (dnfFormula (Yasuhara.Step2.render (Yasuhara.Step4.render d))))
      (Original.expand (Yasuhara.Step5.step5 d).render)) := by
  rw [Fourth.renderMap]
  exact stageMap d

theorem firstFive {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (Original.expand (Yasuhara.Step5.firstFive q).render)) :=
  iff_trans (ex_congr (Fourth.firstFour q)) (stage _)

theorem contextProof {m n : ℕ} (c : Context m n) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (.ex (ComputabilityFoundation.qfToCore q))))
      (Original.expand (c.plug (Yasuhara.Step5.firstFive q).render))) :=
  context_congr c _ _ (firstFive q)

theorem certificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (Original.expand (Yasuhara.Step5.firstFive q).render)) c = true :=
  certificate_of_derivation (firstFive q)

end Fifth
end YuTong.Presburger.PsDerivations
