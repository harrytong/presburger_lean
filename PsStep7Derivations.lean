module

public import PsStep6Derivations

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsDerivations
namespace Seventh

abbrev A {n : ℕ} (K : ℕ) (s u l : Term n) (z : Yasuhara.Step3.Constraint) (x : Term n) :=
  Sixth.atTerm K s (some u) (some l) (some z) x

abbrev X {n : ℕ} (K : ℕ) (s u l : Term n) (z : Yasuhara.Step3.Constraint) :=
  Sixth.E K s (some u) (some l) (some z)

def unitC (N : ℕ) (hp : 0 < N) (i : ℕ) : Yasuhara.Step3.Constraint := ⟨1, by decide, N, hp, i⟩

abbrev coreX {n : ℕ} (c : Yasuhara.Step6.Core n) :=
  X c.coefficient c.residual c.upper c.lower c.congruence

theorem liftScale {n : ℕ} (k : ℕ) (s : Term n) :
    Sixth.lift (Term.scale k s) = Term.scale k (Sixth.lift s) :=
  rename_scale Fin.succ s k

theorem liftA {n : ℕ} (K : ℕ) (s u l : Term n) (z : Yasuhara.Step3.Constraint) (y : Term n) :
    PsLogic.liftFormula (A K s u l z y) =
      A K (Sixth.lift s) (Sixth.lift u) (Sixth.lift l) z (Sixth.lift y) := by
  unfold PsLogic.liftFormula A
  rw [Sixth.substAt]
  simp only [Option.map, substTerm_varRename, Sixth.lift, Original.liftTerm]

theorem replaceAt {n : ℕ} {Δ : List (S n)} (K : ℕ) (s u l : Term n) (z : Yasuhara.Step3.Constraint)
    {x y : Term n} (e : Sixth.H Δ (.eq x y)) (h : Sixth.H Δ (A K s u l z x)) :
    Sixth.H Δ (A K s u l z y) := by
  have tr := equality_replace PsCalculus.PsTheory (Sixth.body K s (some u) (some l) (some z)) x y
  simp only [Sixth.instanceBody] at tr
  exact Local.mp (Local.mp (.known tr) e).iffForward h

theorem weakenModulus {n : ℕ} (L N : ℕ) (s t : Term n) :
    Ps (.imp (Original.congruent (L*N) s t) (Original.congruent L s t)) := by
  let w : Term (n+1) := .var 0
  apply exists_map (congrBody (L*N) s t) (congrBody L s t) (Term.scale N w)
  rw [lifted_congrBody_instance]
  have e := eq_symm (scale_product w L N)
  exact iff_forward (or_congr
    (equation_congr (PsCalculus.term_reflexivity _ (Sixth.lift s)) (add_left_congr e (Sixth.lift t)))
    (equation_congr (PsCalculus.term_reflexivity _ (Sixth.lift t)) (add_left_congr e (Sixth.lift s))))

theorem imageZero {n : ℕ} {Δ : List (S n)} (L N i : ℕ) (y : Term n)
    (h : Sixth.H Δ (Original.congruent (L*N) (Term.scale 1 y) (Term.numeral (L*i)))) :
    Sixth.H Δ (Original.congruent L y .zero) := by
  have hy := Local.mp (.known (weakenModulus L N _ _)) h
  have h₁ := hy.congrTransport (.known (scale_one y)) (.known (eq_symm (scale_numeral n L i)))
  have h₂ : Sixth.H Δ (Original.congruent L (Term.scale L (Term.numeral i)) .zero) :=
    (Local.known (congruent_multiples L (Term.numeral i) (.zero : Term n))).congrTransport
      (.known (PsCalculus.term_reflexivity _ _)) (.known (scale_zero n L))
  exact h₁.congrTrans h₂

theorem scaledValue {n : ℕ} (k K : ℕ) (x s : Term n) :
    Ps (.eq (Sixth.valAt 1 (Term.scale (k*K) x) (Term.scale k s)) (Term.scale k (Sixth.valAt K x s))) :=
  eq_trans (Sixth.oneVal _ _) (eq_trans (add_right_congr (eq_symm (scale_product x k K)) _)
    (eq_symm (scale_sum (Term.scale K x) s k)))

theorem onImage {n : ℕ} (k K N i : ℕ) (hk : 0 < k) (hL : 0 < k*K) (hN : 0 < N)
    (s u l x : Term n) :
    Ps (.iff (A 1 (Term.scale k s) (Term.scale k u) (Term.scale k l)
        (unitC ((k*K)*N) (Nat.mul_pos hL hN) ((k*K)*i)) (Term.scale (k*K) x))
      (A K s u l (unitC N hN i) x)) := by
  let L := k*K
  have e := scaledValue k K x s
  have hu := iff_trans (less_left_congr e (Term.scale k u)) (Third.scaleOrder k hk _ u)
  have hl := iff_trans (less_right_congr e (Term.scale k l)) (Third.scaleOrder k hk l _)
  have hc := iff_trans
    (congruent_congr (L*N) (scale_one (Term.scale L x)) (eq_symm (scale_numeral n L i)))
    (iff_trans (congruent_scale_cancel L hL N x (Term.numeral i))
      (iff_symm (congruent_left_congr N (scale_one x) (Term.numeral i))))
  exact and_congr hu (and_congr hl (and_congr hc (iff_refl _ _)))

theorem recover {n : ℕ} {Δ : List (S n)} (k K N i : ℕ) (hk : 0 < k) (hL : 0 < k*K) (hN : 0 < N)
    (s u l y : Term n)
    (g : Sixth.H Δ (A 1 (Term.scale k s) (Term.scale k u) (Term.scale k l)
      (unitC ((k*K)*N) (Nat.mul_pos hL hN) ((k*K)*i)) y)) :
    Sixth.H Δ (X K s u l (unitC N hN i)) := by
  let L := k*K
  let z := unitC (L*N) (Nat.mul_pos hL hN) (L*i)
  let G := A 1 (Term.scale k s) (Term.scale k u) (Term.scale k l) z y
  let B := Sixth.hitBody L .zero (.add y .zero)
  have h0 := imageZero L N i y g.andRight.andRight.andLeft
  have hit : Sixth.H Δ (.ex B) := Local.mp (.known (Sixth.imageHit L .zero y)) h0
  have pair := Local.mp (.known (iff_backward (exists_guard PsCalculus.PsTheory G B))) (g.andIntro hit)
  let C := Original.Syntax.conj (PsLogic.liftFormula G) B
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) C
  let x : Term (n+1) := .var 0
  have eqn : Sixth.H [C] (.eq (.add (Term.scale L x) .zero) (.add (Sixth.lift y) .zero)) := h.andRight
  have xy : Sixth.H [C] (.eq (Sixth.lift y) (Term.scale L x)) :=
    ((Local.known (eq_symm (PsOpenAxioms.p4_term_provable (Term.scale L x)))).eqTrans
      (eqn.eqTrans (.known (PsOpenAxioms.p4_term_provable (Sixth.lift y))))).eqSymm
  have hg := h.andLeft
  change Sixth.H [C] (PsLogic.liftFormula (A 1 (Term.scale k s) (Term.scale k u) (Term.scale k l) z y)) at hg
  rw [liftA] at hg
  simp only [liftScale] at hg
  have hs := replaceAt 1 _ _ _ z xy hg
  have hb := Local.mp (.known (iff_forward (onImage k K N i hk hL hN
    (Sixth.lift s) (Sixth.lift u) (Sixth.lift l) x))) hs
  exact Local.mp (.known (ex_mono hb.deduct.close)) pair

theorem scaledExists {n : ℕ} (k K N i : ℕ) (hk : 0 < k) (hL : 0 < k*K) (hN : 0 < N)
    (s u l : Term n) :
    Ps (.iff (X K s u l (unitC N hN i))
      (X 1 (Term.scale k s) (Term.scale k u) (Term.scale k l)
        (unitC ((k*K)*N) (Nat.mul_pos hL hN) ((k*K)*i)))) := by
  let z := unitC ((k*K)*N) (Nat.mul_pos hL hN) ((k*K)*i)
  let x : Term (n+1) := .var 0
  apply iff_intro
  · let B := Sixth.body K s (some u) (some l) (some (unitC N hN i))
    apply exists_elim B (X 1 (Term.scale k s) (Term.scale k u) (Term.scale k l) z)
    rw [Sixth.liftE]
    simp only [Option.map, liftScale]
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
    have hs := Local.mp (.known (iff_backward (onImage k K N i hk hL hN
      (Sixth.lift s) (Sixth.lift u) (Sixth.lift l) x))) h
    exact (Sixth.witness 1 (Term.scale k (Sixth.lift s)) (some (Term.scale k (Sixth.lift u)))
      (some (Term.scale k (Sixth.lift l))) (some z) (Term.scale (k*K) x) hs).deduct.close
  · let B := Sixth.body 1 (Term.scale k s) (some (Term.scale k u)) (some (Term.scale k l)) (some z)
    apply exists_elim B (X K s u l (unitC N hN i))
    rw [Sixth.liftE]
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
    change Sixth.H [B] (A 1 (Sixth.lift (Term.scale k s)) (Sixth.lift (Term.scale k u))
      (Sixth.lift (Term.scale k l)) z x) at h
    simp only [liftScale] at h
    exact (recover k K N i hk hL hN (Sixth.lift s) (Sixth.lift u) (Sixth.lift l) x h).deduct.close

/-- The same ordered, right-associated disjunction as the pending-branch renderer. -/
def choices {α : Type} {n : ℕ} (f : α → S n) : List α → S n
  | [] => Solver.bot
  | a :: xs => .disj (f a) (choices f xs)

theorem choiceIntro {α : Type} {n : ℕ} {Δ : List (S n)} (f : α → S n)
    (xs : List α) (a : α) (hm : a ∈ xs) (h : Sixth.H Δ (f a)) : Sixth.H Δ (choices f xs) := by
  induction xs with
  | nil => cases hm
  | cons b xs ih =>
    rcases List.mem_cons.mp hm with he | ht
    · subst b
      exact h.orLeft
    · exact (ih ht).orRight

theorem choiceCases {α : Type} {n : ℕ} {Δ : List (S n)} (f : α → S n)
    (xs : List α) (G : S n) (h : Sixth.H Δ (choices f xs))
    (each : ∀ a ∈ xs, Sixth.H (f a :: Δ) G) : Sixth.H Δ G := by
  induction xs generalizing Δ with
  | nil => exact Solver.botElim h G
  | cons b xs ih =>
    apply h.orElim (each b List.mem_cons_self)
    apply ih (Δ := choices f xs :: Δ) (Local.here (choices f xs))
    intro a ha
    apply Local.weaken _ (each a (List.mem_cons_of_mem _ ha))
    intro F hF
    rcases List.mem_cons.mp hF with e | e
    · subst F
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem choiceCongr {α : Type} {n : ℕ} (xs : List α) (f g : α → S n)
    (h : ∀ a ∈ xs, Ps (.iff (f a) (g a))) : Ps (.iff (choices f xs) (choices g xs)) := by
  induction xs with
  | nil => exact iff_refl _ _
  | cons a xs ih => exact or_congr (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem choiceMap {α β : Type} {n : ℕ} (xs : List α) (f : β → S n) (g : α → β) :
    choices f (xs.map g) = choices (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Original.Syntax.disj (f (g a))) ih

theorem existsChoices {α : Type} {n : ℕ} (f : α → S (n+1)) (xs : List α) :
    Ps (.iff (.ex (choices f xs)) (choices (fun a => .ex (f a)) xs)) := by
  induction xs with
  | nil => exact exists_vacuous _ (Solver.bot : S n)
  | cons a xs ih => exact iff_trans (exists_disjunction _ _ _) (or_congr (iff_refl _ _) ih)

theorem guardedChoices {α : Type} {n : ℕ} (G : S n) (f : α → S n) (xs : List α) :
    Ps (.iff (.conj G (choices f xs)) (choices (fun a => .conj G (f a)) xs)) := by
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    apply choiceCases f xs _ h.andRight
    intro a ha
    exact choiceIntro _ xs a ha ((h.andLeft.push _).andIntro (Local.here _))
  · intro h
    apply choiceCases (fun a => .conj G (f a)) xs _ h
    intro a ha
    have j := Local.here (Γ := PsCalculus.PsTheory) (Δ := Δ) (.conj G (f a))
    exact j.andLeft.andIntro (choiceIntro f xs a ha j.andRight)

theorem residueTransport {n : ℕ} {Δ : List (S n)} (z : Yasuhara.Step3.Constraint)
    (x : Term n) (i : ℕ) (h : Sixth.H Δ (Original.congruent z.modulus x (Term.numeral i))) :
    Sixth.H Δ (Original.congruent z.modulus (Term.scale z.coefficient x) (Term.numeral (z.coefficient*i))) :=
  (Solver.LocalScale h z.coefficient).congrTransport (.known (PsCalculus.term_reflexivity _ _))
    (.known (scale_numeral n z.coefficient i))

def refinedBody {n : ℕ} (c : Yasuhara.Step6.Core n) (i : Fin c.congruence.modulus) : S (n+1) :=
  Sixth.body c.coefficient c.residual (some c.upper) (some c.lower)
    (some (unitC c.congruence.modulus c.congruence.modulus_pos i.val))

theorem splitBody {n : ℕ} (c : Yasuhara.Step6.Core n) :
    Ps (.iff (Sixth.body c.coefficient c.residual (some c.upper) (some c.lower) (some c.congruence))
      (choices (refinedBody c) (Yasuhara.Step7.residues c))) := by
  let z := c.congruence
  let x : Term (n+1) := .var 0
  let B := Sixth.body c.coefficient c.residual (some c.upper) (some c.lower) (some z)
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    have cover : Sixth.H Δ (residueFormula z.modulus z.modulus_pos x) :=
      .known (congruent_residue_cover z.modulus z.modulus_pos x)
    apply cover.dnfCases
    intro cl hcl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hcl
    let C := clauseFormula [Yasuhara.PositiveAtom.cong z.modulus z.modulus_pos x (Term.numeral j)]
    let i : Fin c.congruence.modulus := ⟨j, List.mem_range.mp hj⟩
    have r : Sixth.H (C :: Δ) (Original.congruent z.modulus x (Term.numeral j)) := (Local.here C).andLeft
    have old : Sixth.H (C :: Δ) B := h.push C
    by_cases good : Cong z.modulus (z.coefficient*j) z.residue
    · have mem := (Yasuhara.Step7.mem_residues c i).mpr good
      apply choiceIntro (refinedBody c) _ i mem
      have r' := r.congrTransport (.known (eq_symm (scale_one x))) (.known (PsCalculus.term_reflexivity _ _))
      exact old.andLeft.andIntro (old.andRight.andLeft.andIntro (r'.andIntro Sixth.trueH))
    · have contra := (residueTransport z x j r).congrSymm.congrTrans old.andRight.andRight.andLeft
      exact contra.explode (.known (Solver.numeralNo (n+1) _ _ _ z.modulus_pos good)) _
  · intro h
    apply choiceCases (refinedBody c) _ _ h
    intro i hi
    have good := (Yasuhara.Step7.mem_residues c i).mp hi
    have b := Local.here (Γ := PsCalculus.PsTheory) (Δ := Δ) (refinedBody c i)
    have r : Sixth.H (refinedBody c i :: Δ) (Original.congruent z.modulus (Term.scale 1 x) (Term.numeral i.val)) :=
      b.andRight.andRight.andLeft
    have r' := r.congrTransport (.known (scale_one x)) (.known (PsCalculus.term_reflexivity _ _))
    have rz := (residueTransport z x i.val r').congrTrans (.known (Solver.numeralYes (n+1) z.modulus (z.coefficient*i.val) z.residue good))
    exact b.andLeft.andIntro (b.andRight.andLeft.andIntro (rz.andIntro Sixth.trueH))

theorem core {n : ℕ} (c : Yasuhara.Step6.Core n) :
    Ps (.iff (coreX c) (choices (fun d : Yasuhara.Step7.Core n => coreX d.toStep6)
      (Yasuhara.Step7.normalizeCore c))) := by
  unfold Yasuhara.Step7.normalizeCore
  rw [choiceMap]
  apply iff_trans (ex_congr (splitBody c))
  apply iff_trans (existsChoices _ _)
  apply choiceCongr
  intro i _
  exact scaledExists c.congruence.coefficient c.coefficient c.congruence.modulus i.val
    c.congruence.coefficient_pos (Yasuhara.Step7.factor_pos c) c.congruence.modulus_pos
    c.residual c.upper c.lower

abbrev guardF {n : ℕ} (g : Yasuhara.Clause n) := Original.expand (Yasuhara.Step5.guardsFormula g)
abbrev branchF {n : ℕ} (b : Yasuhara.Step6.Branch n) := Original.Syntax.conj (guardF b.guards) (coreX b.core)

theorem process {n : ℕ} (b : Yasuhara.Step6.Branch n) :
    Ps (.iff (branchF b) (choices (fun d : Yasuhara.Step7.Branch n => branchF d.toStep6)
      (Yasuhara.Step7.processBranch b))) := by
  unfold Yasuhara.Step7.processBranch
  rw [choiceMap]
  exact iff_trans (and_congr (iff_refl _ (guardF b.guards)) (core b.core))
    (guardedChoices (guardF b.guards) _ _)

theorem appendChoices {α : Type} {n : ℕ} (f : α → S n) (a b : List α) :
    Ps (.iff (choices f (a ++ b)) (.disj (choices f a) (choices f b))) := by
  induction a with
  | nil => exact iff_symm (Third.botOr _)
  | cons x xs ih => exact iff_trans (or_congr (iff_refl _ (f x)) ih) (Fifth.groupPending _ _ _)

theorem traverse {n : ℕ} (bs : List (Yasuhara.Step6.Branch n)) :
    Ps (.iff (choices branchF bs) (choices (fun d : Yasuhara.Step7.Branch n => branchF d.toStep6)
      (bs.flatMap Yasuhara.Step7.processBranch))) := by
  induction bs with
  | nil => exact iff_refl _ _
  | cons b bs ih => exact iff_trans (or_congr (process b) ih) (iff_symm (appendChoices _ _ _))

theorem pendingRender {n : ℕ} (bs : List (Yasuhara.Step6.Branch n)) :
    Sixth.pendingF (bs.map Yasuhara.Step6.Branch.toStep5) = choices branchF bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Original.Syntax.disj (.conj (guardF b.guards) (.ex (Original.expand b.core.toBody.render)))
      (Sixth.pendingF (bs.map Yasuhara.Step6.Branch.toStep5)) = .disj (branchF b) (choices branchF bs)
    simp only [Sixth.renderBody, ih, branchF, coreX, X, Sixth.E, Yasuhara.Step6.Core.toBody]

theorem renderChoices {n : ℕ} (o : Yasuhara.Step6.Output n) :
    Original.expand (Yasuhara.Step6.render o) = .disj (choices branchF o.pending) (dnfFormula o.independent) := by
  rw [Sixth.rendered]
  exact congrArg (fun a => Original.Syntax.disj a (dnfFormula o.independent)) (pendingRender o.pending)

theorem stage {n : ℕ} (o : Yasuhara.Step6.Output n) :
    Ps (.iff (Original.expand (Yasuhara.Step6.render o)) (Original.expand (Yasuhara.Step7.render (Yasuhara.Step7.step7 o)))) := by
  unfold Yasuhara.Step7.render
  rw [renderChoices, renderChoices]
  change Ps (.iff (.disj (choices branchF o.pending) (dnfFormula o.independent))
    (.disj (choices branchF ((o.pending.flatMap Yasuhara.Step7.processBranch).map Yasuhara.Step7.Branch.toStep6))
      (dnfFormula o.independent)))
  rw [choiceMap]
  exact or_congr (traverse o.pending) (iff_refl _ _)

theorem firstSeven {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (Original.expand (Yasuhara.Step7.render (Yasuhara.Step7.firstSeven q)))) :=
  iff_trans (Sixth.firstSix q) (stage _)

theorem contextProof {n m : ℕ} (c : Context m n) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (.ex (ComputabilityFoundation.qfToCore q))))
      (Original.expand (c.plug (Yasuhara.Step7.render (Yasuhara.Step7.firstSeven q))))) :=
  context_congr c _ _ (firstSeven q)

theorem certificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (Original.expand (Yasuhara.Step7.render (Yasuhara.Step7.firstSeven q)))) c = true :=
  certificate_of_derivation (firstSeven q)

end Seventh
end YuTong.Presburger.PsDerivations
