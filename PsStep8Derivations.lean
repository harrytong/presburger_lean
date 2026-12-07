module

public import PsStep7Derivations

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsDerivations
namespace Eighth


abbrev off {n : ℕ} (a : Term n) (j : ℕ) := a.add (Term.numeral j)

theorem offsetSucc {n : ℕ} (a : Term n) (j : ℕ) :
    Ps (.eq (off a.succ j) (off a (j+1))) :=
  eq_trans (succ_add a _) (eq_symm (PsOpenAxioms.p5_terms_provable a _))

theorem baseLeSum {n : ℕ} (a b : Term n) : Ps (Fourth.leF a (a.add b)) :=
  ((Local.mp (.known (less_extend_add a a.succ b)) (.known (less_successor a))).lessTransport
    (.known (PsCalculus.term_reflexivity _ a)) (.known (succ_add a b)) : Sixth.H [] _).close

/-- If v is in the j-th residue class above a, the representatives a+d
for d<j are excluded one at a time inside Ps. -/
theorem leastOffset {n : ℕ} {Δ : List (S n)} (N j : ℕ) (hp : 0 < N) (hj : j < N)
    (a v : Term n) (lo : Sixth.H Δ (Fourth.leF a v))
    (hc : Sixth.H Δ (Original.congruent N v (off a j))) :
    Sixth.H Δ (Fourth.leF (off a j) v) := by
  have walk (d : ℕ) (hd : d ≤ j) : Sixth.H Δ (Fourth.leF (off a d) v) := by
    induction d with
    | zero =>
      exact lo.lessTransport (.known (eq_symm (PsOpenAxioms.p4_term_provable a)))
        (.known (PsCalculus.term_reflexivity _ _))
    | succ d ih =>
      have prev := ih (by omega)
      have cases' := Local.mp (.known (iff_forward (less_upper_successor (off a d) v))) prev
      apply cases'.orElim
      · let E := Original.Syntax.eq (off a d) v
        have bad := (hc.push E).congrTransport (Local.here E).eqSymm (.known (PsCalculus.term_reflexivity _ _))
        have diff := Local.mp (.known (iff_forward (congruent_add_left N a _ _))) bad
        exact diff.explode (.known (not_congruent_distinct_residues n N d j hp (by omega) hj (by omega))) _
      · let L := Original.less (off a d) v
        have strict : Sixth.H (L :: Δ) L := Local.here L
        have nxt := Local.mp (.known (iff_backward (less_successor_successor (off a d) v))) strict
        exact nxt.lessTransport (.known (eq_symm (PsOpenAxioms.p5_terms_provable a (Term.numeral d))))
          (.known (PsCalculus.term_reflexivity _ _))
  exact walk j (Nat.le_refl _)

abbrev window {n N : ℕ} (s l u : Term n) (m : ℕ) (i : Fin N) : S n :=
  .conj (Fourth.leF s l) (.conj (Original.less (off l (i.val+1)) u)
    (Original.congruent N (off l (i.val+1)) (off s m)))

abbrev answer {n : ℕ} (N m : ℕ) (s l u : Term n) : S n :=
  .disj (.conj (Original.less l s) (Original.less (off s m) u))
    (Seventh.choices (window s l u m) (List.finRange N))

theorem valueCongr {n : ℕ} {Δ : List (S n)} (N m : ℕ) (s y : Term n)
    (hc : Sixth.H Δ (Original.congruent N (Term.scale 1 y) (Term.numeral m))) :
    Sixth.H Δ (Original.congruent N (s.add y) (off s m)) := by
  have h := hc.congrTransport (.known (scale_one y)) (.known (PsCalculus.term_reflexivity _ _))
  exact Local.mp (.known (iff_backward (congruent_add_left N s y (Term.numeral m)))) h

theorem forwardAt {n : ℕ} {Δ : List (S n)} (N m : ℕ) (hp : 0 < N) (hm : m < N)
    (s l u y : Term n) (h : Sixth.H Δ (Seventh.A 1 s u l (Seventh.unitC N hp m) y)) :
    Sixth.H Δ (answer N m s l u) := by
  let v := s.add y
  have e := eq_trans (Sixth.oneVal y s) (add_comm y s)
  have hu : Sixth.H Δ (Original.less v u) := h.andLeft.lessTransport (.known e) (.known (PsCalculus.term_reflexivity _ _))
  have hl : Sixth.H Δ (Original.less l v) := h.andRight.andLeft.lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known e)
  have hc := valueCongr N m s y h.andRight.andRight.andLeft
  have cases' : Sixth.H Δ (.disj (Original.less l s) (.neg (Original.less l s))) := .known (excluded_middle _ _)
  apply cases'.orElim
  · have bound := leastOffset N m hp hm s v (.known (baseLeSum s y)) hc
    exact ((Local.here (Original.less l s)).andIntro ((Fourth.le_lt bound hu).push _)).orLeft
  · let D := Original.Syntax.neg (Original.less l s)
    have hs : Sixth.H (D :: Δ) (Fourth.leF s l) :=
      Local.mp (.known (iff_forward (not_less_upper_successor l s))) (Local.here D)
    let w := v.add (Term.scale (N-1) l.succ)
    have cover : Sixth.H (D :: Δ) (residueFormula N hp w) := .known (congruent_residue_cover N hp w)
    apply cover.dnfCases
    intro c mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    have hj' := List.mem_range.mp hj
    let C := clauseFormula [Yasuhara.PositiveAtom.cong N hp w (Term.numeral j)]
    have r : Sixth.H (C :: D :: Δ) (Original.congruent N w (Term.numeral j)) := (Local.here C).andLeft
    have shifted := Local.mp (.known (complementary_residue_shift N hp v l.succ j)) r
    have start := Local.mp (.known (iff_backward (less_successor_successor l v))) hl
    have bound := leastOffset N j hp hj' l.succ v ((start.push D).push C) shifted
    have top := (Fourth.le_lt bound ((hu.push D).push C)).lessTransport (.known (offsetSucc l j))
      (.known (PsCalculus.term_reflexivity _ _))
    have congr := (shifted.congrSymm.congrTrans ((hc.push D).push C)).congrTransport
      (.known (offsetSucc l j)) (.known (PsCalculus.term_reflexivity _ _))
    let i : Fin N := ⟨j, hj'⟩
    exact (Seventh.choiceIntro (window s l u m) (List.finRange N) i (by simp)
      ((hs.push C).andIntro (top.andIntro congr))).orRight

theorem liftOff {n : ℕ} (s : Term n) (m : ℕ) :
    Sixth.lift (off s m) = off (Sixth.lift s) m := by
  simp only [Sixth.lift, Original.liftTerm, off, Term.rename, rename_numeral]

theorem liftWindow {n N : ℕ} (s l u : Term n) (m : ℕ) (i : Fin N) :
    PsLogic.liftFormula (window s l u m i) = window (Sixth.lift s) (Sixth.lift l) (Sixth.lift u) m i := by
  change Original.Syntax.conj (PsLogic.liftFormula (Original.less s l.succ))
    (.conj (PsLogic.liftFormula (Original.less (off l (i.val+1)) u))
      (PsLogic.liftFormula (Original.congruent N (off l (i.val+1)) (off s m)))) = _
  have shift (a : Term n) (j : ℕ) : Original.liftTerm (off a j) = off (Sixth.lift a) j := liftOff a j
  simp only [lift_less, lift_congruent, shift]
  rfl

theorem liftChoices {α : Type} {n : ℕ} (f : α → S n) (g : α → S (n+1))
    (h : ∀ a, PsLogic.liftFormula (f a) = g a) (xs : List α) :
    PsLogic.liftFormula (Seventh.choices f xs) = Seventh.choices g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg₂ Original.Syntax.disj (h a) ih

theorem liftAnswer {n : ℕ} (N m : ℕ) (s l u : Term n) :
    PsLogic.liftFormula (answer N m s l u) = answer N m (Sixth.lift s) (Sixth.lift l) (Sixth.lift u) := by
  apply congrArg₂ Original.Syntax.disj
  · apply congrArg₂ Original.Syntax.conj (lift_less l s)
    exact (lift_less (off s m) u).trans (congrArg (fun t => Original.less t (Sixth.lift u)) (liftOff s m))
  · exact liftChoices _ _ (liftWindow s l u m) _

/-- Open the additive gap with a fresh bound variable and cancel the residual
in the congruence to recover the original existential witness. -/
theorem fromValue {n : ℕ} {Δ : List (S n)} (N m : ℕ) (hp : 0 < N) (s l u v : Term n)
    (hs : Sixth.H Δ (Original.less s v)) (hl : Sixth.H Δ (Original.less l v))
    (hu : Sixth.H Δ (Original.less v u)) (hc : Sixth.H Δ (Original.congruent N v (off s m))) :
    Sixth.H Δ (Seventh.X 1 s u l (Seventh.unitC N hp m)) := by
  let G := Original.Syntax.conj (Original.less v u) (.conj (Original.less l v) (Original.congruent N v (off s m)))
  let B := Sixth.hitBody 1 s v
  have hit := Local.mp (.known (Sixth.lessHit s v)) hs
  have both := Local.mp (.known (iff_backward (exists_guard PsCalculus.PsTheory G B)))
    ((hu.andIntro (hl.andIntro hc)).andIntro hit)
  let C := Original.Syntax.conj (PsLogic.liftFormula G) B
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) C
  let x : Term (n+1) := .var 0
  have he : Sixth.H [C] (.eq (Sixth.valAt 1 x (Sixth.lift s)) (Sixth.lift v)) := h.andRight
  have g := h.andLeft
  change Sixth.H [C] (.conj (PsLogic.liftFormula (Original.less v u))
    (.conj (PsLogic.liftFormula (Original.less l v)) (PsLogic.liftFormula (Original.congruent N v (off s m))))) at g
  rw [lift_less, lift_less, lift_congruent] at g
  have e := eq_trans (Sixth.oneVal x (Sixth.lift s)) (add_comm x (Sixth.lift s))
  have r := g.andRight.andRight.congrTransport (he.eqSymm.eqTrans (.known e)) (.known (PsCalculus.term_reflexivity _ _))
  change Sixth.H [C] (Original.congruent N ((Sixth.lift s).add x) (Sixth.lift (off s m))) at r
  rw [liftOff] at r
  have cut := Local.mp (.known (iff_forward (congruent_add_left N (Sixth.lift s) x (Term.numeral m)))) r
  have scaled := cut.congrTransport (.known (eq_symm (scale_one x))) (.known (PsCalculus.term_reflexivity _ _))
  have old : Sixth.H [C] (Sixth.body 1 s (some u) (some l) (some (Seventh.unitC N hp m))) :=
    (g.andLeft.lessTransport he.eqSymm (.known (PsCalculus.term_reflexivity _ _))).andIntro
      ((g.andRight.andLeft.lessTransport (.known (PsCalculus.term_reflexivity _ _)) he.eqSymm).andIntro
        (scaled.andIntro Sixth.trueH))
  exact Local.mp (.known (ex_mono old.deduct.close)) both

theorem backwardAt {n : ℕ} {Δ : List (S n)} (N m : ℕ) (hp : 0 < N) (s l u : Term n)
    (h : Sixth.H Δ (answer N m s l u)) : Sixth.H Δ (Seventh.X 1 s u l (Seventh.unitC N hp m)) := by
  apply h.orElim
  · let G := Original.Syntax.conj (Original.less l s) (Original.less (off s m) u)
    have g := Local.here (Γ := PsCalculus.PsTheory) (Δ := Δ) G
    let x : Term n := Term.numeral m
    have e := eq_trans (Sixth.oneVal x s) (add_comm x s)
    have lo := Local.mp (.known (less_extend_add l s x)) g.andLeft
    have r : Sixth.H (G :: Δ) (Original.congruent N (Term.scale 1 x) x) :=
      Local.mp (.known (equality_implies_congruent N _ _)) (.known (scale_one x))
    exact Sixth.witness 1 s (some u) (some l) (some (Seventh.unitC N hp m)) x
      ((g.andRight.lessTransport (.known (eq_symm e)) (.known (PsCalculus.term_reflexivity _ _))).andIntro
        ((lo.lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known (eq_symm e))).andIntro
          (r.andIntro Sixth.trueH)))
  · let W := Seventh.choices (window s l u m) (List.finRange N)
    apply Seventh.choiceCases (window s l u m) (List.finRange N) _ (Local.here (Δ := Δ) W)
    intro i _
    have g := Local.here (Γ := PsCalculus.PsTheory) (Δ := W :: Δ) (window s l u m i)
    have lo := less_of_witness l (off l (i.val+1)) (Term.numeral i.val) (PsCalculus.term_reflexivity _ _)
    exact fromValue N m hp s l u _ (Fourth.le_lt g.andLeft (.known lo)) (.known lo)
      g.andRight.andLeft g.andRight.andRight

theorem windowProof {n : ℕ} (N m : ℕ) (hp : 0 < N) (hm : m < N) (s l u : Term n) :
    Ps (.iff (Seventh.X 1 s u l (Seventh.unitC N hp m)) (answer N m s l u)) := by
  apply iff_intro
  · let B := Sixth.body 1 s (some u) (some l) (some (Seventh.unitC N hp m))
    apply exists_elim B (answer N m s l u)
    rw [liftAnswer]
    exact (forwardAt N m hp hm (Sixth.lift s) (Sixth.lift l) (Sixth.lift u) (.var 0)
      (Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B)).deduct.close
  · exact (backwardAt N m hp s l u (Local.here (Δ := []) (answer N m s l u))).deduct.close

abbrev expr {n : ℕ} (e : Yasuhara.Step8.Expr n) := Original.expand e.toFormula

theorem anyExpr {α : Type} {n : ℕ} (f : α → Yasuhara.Step8.Expr n) (xs : List α) :
    expr (Yasuhara.Step8.Expr.any (xs.map f)) = Seventh.choices (fun x => expr (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (Original.Syntax.disj (expr (f a))) ih

theorem coreProof {n : ℕ} (c : Yasuhara.Step7.Core n) :
    Ps (.iff (Seventh.coreX c.toStep6) (expr (Yasuhara.Step8.eliminateCore c))) := by
  change Ps (.iff (Seventh.coreX c.toStep6) (.disj (expr (Yasuhara.Step8.smallCase c))
    (expr (Yasuhara.Step8.Expr.any ((List.finRange c.modulus).map (Yasuhara.Step8.windowCase c))))))
  rw [anyExpr]
  exact windowProof c.modulus c.residue c.modulus_pos c.residue_lt c.residual c.lower c.upper

theorem guardExpr {n : ℕ} (c : Yasuhara.Clause n) :
    expr (Yasuhara.Step8.Expr.ofClause c) = Seventh.guardF c := by
  induction c with
  | nil => rfl
  | cons a c ih => exact congrArg (Original.Syntax.conj (atomFormula a)) ih

theorem independentExpr {n : ℕ} (d : Yasuhara.DNF n) :
    expr (Yasuhara.Step8.Expr.ofDNF d) = dnfFormula d := by
  induction d with
  | nil => rfl
  | cons c d ih => exact congrArg₂ Original.Syntax.disj ((guardExpr c).trans (clauseFormula_render c).symm) ih

theorem stage {n : ℕ} (o : Yasuhara.Step7.Output n) :
    Ps (.iff (Original.expand (Yasuhara.Step7.render o)) (expr (Yasuhara.Step8.step8 o))) := by
  unfold Yasuhara.Step7.render
  rw [Seventh.renderChoices]
  change Ps (.iff (.disj (Seventh.choices Seventh.branchF (o.pending.map Yasuhara.Step7.Branch.toStep6)) (dnfFormula o.independent))
    (.disj (expr (Yasuhara.Step8.Expr.any (o.pending.map Yasuhara.Step8.processBranch)))
      (expr (Yasuhara.Step8.Expr.ofDNF o.independent))))
  rw [Seventh.choiceMap, anyExpr, independentExpr]
  refine or_congr ?_ (iff_refl _ _)
  apply Seventh.choiceCongr
  intro b _
  change Ps (.iff (.conj (Seventh.guardF b.guards) (Seventh.coreX b.core.toStep6))
    (.conj (expr (Yasuhara.Step8.Expr.ofClause b.guards)) (expr (Yasuhara.Step8.eliminateCore b.core))))
  rw [guardExpr]
  exact and_congr (iff_refl _ _) (coreProof b.core)

theorem firstEight {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q))) (expr (Yasuhara.Step8.firstEight q))) :=
  iff_trans (Seventh.firstSeven q) (stage _)

theorem firstNine {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (Original.expand (Yasuhara.Step9.render (Yasuhara.Step9.firstNine q)))) :=
  iff_trans (firstEight q) (iff_symm (step9_derivation _ _))

theorem nineContext {n m : ℕ} (c : Context m n) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (.ex (ComputabilityFoundation.qfToCore q))))
      (Original.expand (c.plug (Yasuhara.Step9.render (Yasuhara.Step9.firstNine q))))) :=
  context_congr c _ _ (firstNine q)

theorem nineCertificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (Original.expand (Yasuhara.Step9.render (Yasuhara.Step9.firstNine q)))) c = true :=
  certificate_of_derivation (firstNine q)

end Eighth
namespace Driver

abbrev F {n : ℕ} (f : Formula n) := Original.expand f
abbrev Q {n : ℕ} (q : QF n) := F (Yasuhara.Step9.embedQF q)

theorem embedCore {n : ℕ} (q : QF n) : Yasuhara.Step9.embedQF q = ComputabilityFoundation.qfToCore q := by
  induction q <;> simp_all [Yasuhara.Step9.embedQF, ComputabilityFoundation.qfToCore]

theorem embedClause {n : ℕ} (c : Yasuhara.Clause n) :
    Q (Yasuhara.clauseQF c) = clauseFormula c := by
  induction c with
  | nil => rfl
  | cons a c ih => exact congrArg (Original.Syntax.conj (atomFormula a)) ih

theorem embedDNF {n : ℕ} (d : Yasuhara.DNF n) : Q (Yasuhara.dnfQF d) = dnfFormula d := by
  induction d with
  | nil => rfl
  | cons c d ih => exact congrArg₂ Original.Syntax.disj (embedClause c) ih

theorem onePass {n : ℕ} (q : QF (n+1)) : Ps (.iff (.ex (Q q)) (Q (Yasuhara.Step9.eliminateQF q))) := by
  change Ps (.iff (.ex (Original.expand (Yasuhara.Step9.embedQF q))) (Q (Yasuhara.dnfQF (Yasuhara.Step9.firstNine q))))
  rw [embedCore, embedDNF, dnfFormula_render]
  exact Eighth.firstNine q

theorem impExpansion {n : ℕ} (a b : S n) : Ps (.iff (.imp a b) (.disj (.neg a) b)) := by
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    have d : Sixth.H Δ (.disj a (.neg a)) := .known (excluded_middle _ _)
    exact d.orElim (Local.mp (h.push _) (Local.here a)).orRight (Local.here (.neg a)).orLeft
  · intro h
    apply h.orElim
    · exact ((Local.here a).explode ((Local.here (.neg a)).push a) b).deduct
    · exact ((Local.here b).push a).deduct

theorem iffExpansion {n : ℕ} (a b : S n) :
    Ps (.iff (.iff a b) (.disj (.conj a b) (.conj (.neg a) (.neg b)))) := by
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    have d : Sixth.H Δ (.disj a (.neg a)) := .known (excluded_middle _ _)
    apply d.orElim
    · exact ((Local.here a).andIntro (Local.mp (h.iffForward.push a) (Local.here a))).orLeft
    · have nb : Sixth.H (.neg a :: Δ) (.neg b) := Local.negIntro
        (Local.mp ((h.iffBackward.push (.neg a)).push b) (Local.here b)) ((Local.here (.neg a)).push b)
      exact ((Local.here (.neg a)).andIntro nb).orRight
  · intro h
    apply h.orElim
    · have g := Local.here (Γ := PsCalculus.PsTheory) (Δ := Δ) (Original.Syntax.conj a b)
      exact (g.andRight.push a).deduct.iffIntro (g.andLeft.push b).deduct
    · have g := Local.here (Γ := PsCalculus.PsTheory) (Δ := Δ) (Original.Syntax.conj (.neg a) (.neg b))
      exact ((Local.here a).explode (g.andLeft.push a) b).deduct.iffIntro
        ((Local.here b).explode (g.andRight.push b) a).deduct

def binarySyntax {n : ℕ} : Yasuhara.Iteration.Binary → S n → S n → S n
  | .conj => Original.Syntax.conj
  | .disj => Original.Syntax.disj
  | .imp => Original.Syntax.imp
  | .iff => Original.Syntax.iff

theorem binaryCongr {n : ℕ} (op : Yasuhara.Iteration.Binary) {a b c d : S n}
    (h : Ps (.iff a b)) (j : Ps (.iff c d)) :
    Ps (.iff (binarySyntax op a c) (binarySyntax op b d)) := by
  cases op
  · exact and_congr h j
  · exact or_congr h j
  · exact imp_congr h j
  · exact iff_congr h j

theorem binaryRender {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n) :
    F (op.formula p q) = binarySyntax op (F p) (F q) := by cases op <;> rfl

theorem binaryDone {n : ℕ} (op : Yasuhara.Iteration.Binary) (a b : QF n) :
    Ps (.iff (binarySyntax op (Q a) (Q b)) (Q (op.qf a b))) := by
  cases op
  · exact iff_refl _ _
  · exact iff_refl _ _
  · exact impExpansion _ _
  · exact iffExpansion _ _

def progressProof {n : ℕ} {f : Formula n} : Yasuhara.Iteration.Progress f → Prop
  | .done q _ _ => Ps (.iff (F f) (Q q))
  | .reduced g _ _ => Ps (.iff (F f) (F g))

theorem combineProof {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n)
    (a : Yasuhara.Iteration.Progress p) (b : Unit → Yasuhara.Iteration.Progress q)
    (h : progressProof a) (j : progressProof (b ())) : progressProof (Yasuhara.Iteration.combine op p q a b) := by
  cases a with
  | reduced g hc hd =>
    simp only [Yasuhara.Iteration.combine, progressProof, binaryRender] at *
    exact binaryCongr op h (iff_refl _ _)
  | done x hc hz =>
    cases he : b () with
    | done y hv hy =>
      simp only [he, Yasuhara.Iteration.combine, progressProof, binaryRender] at *
      exact iff_trans (binaryCongr op h j) (binaryDone op x y)
    | reduced g hv hd =>
      simp only [he, Yasuhara.Iteration.combine, progressProof, binaryRender] at *
      exact binaryCongr op (iff_refl _ _) j

theorem advanceProof {n : ℕ} (f : Formula n) : progressProof (Yasuhara.Iteration.advance f) := by
  induction f with
  | atom a => exact iff_refl _ _
  | top => exact iff_refl _ _
  | bot => exact iff_refl _ _
  | neg p ih =>
    cases he : Yasuhara.Iteration.advance p <;> simp only [Yasuhara.Iteration.advance, he, Yasuhara.Iteration.underNeg, progressProof] at * <;>
      exact neg_congr ih
  | conj p q hp hq => exact combineProof .conj p q (Yasuhara.Iteration.advance p) (fun _ => Yasuhara.Iteration.advance q) hp hq
  | disj p q hp hq => exact combineProof .disj p q (Yasuhara.Iteration.advance p) (fun _ => Yasuhara.Iteration.advance q) hp hq
  | imp p q hp hq => exact combineProof .imp p q (Yasuhara.Iteration.advance p) (fun _ => Yasuhara.Iteration.advance q) hp hq
  | iff p q hp hq => exact combineProof .iff p q (Yasuhara.Iteration.advance p) (fun _ => Yasuhara.Iteration.advance q) hp hq
  | ex p ih =>
    cases he : Yasuhara.Iteration.advance p with
    | done q hc hz =>
      simp only [he, progressProof] at ih
      simp only [Yasuhara.Iteration.advance, he, Yasuhara.Iteration.underEx, progressProof]
      change Ps (.iff (.ex (F p)) (Q (Yasuhara.Step9.eliminateQF q)))
      exact iff_trans (ex_congr ih) (onePass q)
    | reduced g hc hd =>
      simp only [he, progressProof] at ih
      simp only [Yasuhara.Iteration.advance, he, Yasuhara.Iteration.underEx, progressProof]
      change Ps (.iff (.ex (F p)) (.ex (F g)))
      exact ex_congr ih
  | all p ih =>
    cases he : Yasuhara.Iteration.advance p with
    | done q hc hz =>
      simp only [he, progressProof] at ih
      simp only [Yasuhara.Iteration.advance, he, Yasuhara.Iteration.underAll, progressProof]
      change Ps (.iff (.all (F p)) (.neg (Q (Yasuhara.Step9.eliminateQF (.neg q)))))
      exact iff_trans (all_congr ih) (iff_trans (all_not_exists_not _ (Q q)) (neg_congr (onePass (.neg q))))
    | reduced g hc hd =>
      simp only [he, progressProof] at ih
      simp only [Yasuhara.Iteration.advance, he, Yasuhara.Iteration.underAll, progressProof]
      change Ps (.iff (.all (F p)) (.all (F g)))
      exact all_congr ih

theorem finishProof {n : ℕ} (f : Formula n) : Ps (.iff (F f) (Q (Yasuhara.Iteration.eliminate f))) := by
  have h := advanceProof f
  cases he : Yasuhara.Iteration.advance f with
  | done q hc hz =>
    rw [ComputabilityFoundation.YasuharaUniformFinish.eliminate_done f q hc hz he]
    simpa only [he, progressProof] using h
  | reduced g hc hd =>
    rw [ComputabilityFoundation.YasuharaUniformFinish.eliminate_reduced f g hc hd he]
    exact iff_trans (by simpa only [he, progressProof] using h) (finishProof g)
  termination_by f.quantifierCount
  decreasing_by omega

end Driver
namespace Historical

abbrev PF {n : ℕ} (p : Yasuhara.Preprocessing.Prenex n) := Driver.F p.render
abbrev EF {n : ℕ} (p : Yasuhara.Preprocessing.ExistentialForm n) := Driver.F p.render

theorem renamedAtom {n m : ℕ} (f : Fin n → Fin m) (a : Atom n) :
    PsArithmetic.subst (fun i => Term.var (f i)) (Original.expandAtom a) =
      Original.expandAtom (Yasuhara.Preprocessing.renameAtom f a) := by
  cases a with
  | eq s t => exact congrArg₂ Original.Syntax.eq (substTerm_varRename f s) (substTerm_varRename f t)
  | lt s t => exact (subst_less _ s t).trans (congrArg₂ Original.less (substTerm_varRename f s) (substTerm_varRename f t))
  | cong k hk s t =>
    exact (subst_congruent _ k s t).trans
      (congrArg₂ (Original.congruent k) (substTerm_varRename f s) (substTerm_varRename f t))

theorem renamedQF {n m : ℕ} (f : Fin n → Fin m) (q : QF n) :
    PsArithmetic.subst (fun i => Term.var (f i)) (Driver.Q q) = Driver.Q (Yasuhara.Preprocessing.renameQF f q) := by
  induction q with
  | atom a => exact renamedAtom f a
  | top => rfl
  | bot => rfl
  | neg p ih => exact congrArg Original.Syntax.neg ih
  | conj p q hp hq => exact congrArg₂ Original.Syntax.conj hp hq
  | disj p q hp hq => exact congrArg₂ Original.Syntax.disj hp hq

theorem raisedMap {n m : ℕ} (f : Fin n → Fin m) :
    PsArithmetic.liftSubst (fun i => Term.var (f i)) = fun i => Term.var (Yasuhara.Preprocessing.liftMap f i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem renamedPrefix : {n m : ℕ} → (f : Fin n → Fin m) → (p : Yasuhara.Preprocessing.Prenex n) →
    PsArithmetic.subst (fun i => Term.var (f i)) (PF p) = PF (p.rename f)
  | _, _, f, .matrix q => renamedQF f q
  | _, _, f, .ex p => by
    apply congrArg Original.Syntax.ex
    change PsArithmetic.subst (PsArithmetic.liftSubst (fun i => Term.var (f i))) (PF p) = _
    rw [raisedMap]
    exact renamedPrefix (Yasuhara.Preprocessing.liftMap f) p
  | _, _, f, .all p => by
    apply congrArg Original.Syntax.all
    change PsArithmetic.subst (PsArithmetic.liftSubst (fun i => Term.var (f i))) (PF p) = _
    rw [raisedMap]
    exact renamedPrefix (Yasuhara.Preprocessing.liftMap f) p

theorem negAll {n : ℕ} (a : S (n+1)) : Ps (.iff (.neg (.all a)) (.ex (.neg a))) :=
  iff_trans (neg_congr (all_not_exists_not _ a)) (double_negation _ _)

theorem negateProof : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) → Ps (.iff (.neg (PF p)) (PF p.negate))
  | _, .matrix _ => iff_refl _ _
  | _, .ex p => iff_trans (not_exists_all_not _ _) (all_congr (negateProof p))
  | _, .all p => iff_trans (negAll _) (ex_congr (negateProof p))

def joinF {n : ℕ} : Yasuhara.Preprocessing.Join → S n → S n → S n
  | .conj => Original.Syntax.conj
  | .disj => Original.Syntax.disj

theorem joinSwap {n : ℕ} (op : Yasuhara.Preprocessing.Join) (a b : S n) : Ps (.iff (joinF op a b) (joinF op b a)) := by
  cases op with
  | conj =>
    apply Third.closeEquiv
    intro Δ
    exact ⟨fun h => h.andRight.andIntro h.andLeft, fun h => h.andRight.andIntro h.andLeft⟩
  | disj =>
    apply Third.closeEquiv
    intro Δ
    exact ⟨fun h => h.orElim (Local.here a).orRight (Local.here b).orLeft,
      fun h => h.orElim (Local.here b).orRight (Local.here a).orLeft⟩

theorem allGuardOr {n : ℕ} (G : S n) (A : S (n+1)) :
    Ps (.iff (.all (.disj (PsLogic.liftFormula G) A)) (.disj G (.all A))) := by
  have x := iff_trans (all_not_exists_not PsCalculus.PsTheory (.disj (PsLogic.liftFormula G) A))
    (neg_congr (ex_congr (neg_disjunction _ _ _)))
  have y := neg_congr (exists_guard PsCalculus.PsTheory (.neg G) (.neg A))
  exact iff_trans x (iff_trans y (iff_trans (neg_conjunction _ _ _)
    (or_congr (double_negation _ G) (iff_symm (all_not_exists_not _ A)))))

theorem pullEx {n : ℕ} (op : Yasuhara.Preprocessing.Join) (a : S n) (b : S (n+1)) :
    Ps (.iff (.ex (joinF op (PsLogic.liftFormula a) b)) (joinF op a (.ex b))) := by
  cases op
  · exact exists_guard _ a b
  · exact iff_trans (exists_disjunction _ _ b) (or_congr (exists_vacuous _ a) (iff_refl _ _))

theorem pullAll {n : ℕ} (op : Yasuhara.Preprocessing.Join) (a : S n) (b : S (n+1)) :
    Ps (.iff (.all (joinF op (PsLogic.liftFormula a) b)) (joinF op a (.all b))) := by
  cases op
  · exact iff_trans (all_conjunction _ _ b) (and_congr (all_vacuous _ a) (iff_refl _ _))
  · exact allGuardOr a b

theorem matrixJoin (op : Yasuhara.Preprocessing.Join) : {n : ℕ} → (p : QF n) → (q : Yasuhara.Preprocessing.Prenex n) →
    Ps (.iff (PF (Yasuhara.Preprocessing.combineMatrix op p q)) (joinF op (Driver.Q p) (PF q)))
  | _, _, .matrix _ => by cases op <;> exact iff_refl _ _
  | _, p, .ex q => by
    have h := matrixJoin op (Yasuhara.Preprocessing.renameQF Fin.succ p) q
    rw [← renamedQF Fin.succ p] at h
    exact iff_trans (ex_congr h) (pullEx op (Driver.Q p) (PF q))
  | _, p, .all q => by
    have h := matrixJoin op (Yasuhara.Preprocessing.renameQF Fin.succ p) q
    rw [← renamedQF Fin.succ p] at h
    exact iff_trans (all_congr h) (pullAll op (Driver.Q p) (PF q))

theorem prefixJoin (op : Yasuhara.Preprocessing.Join) : {n : ℕ} → (p q : Yasuhara.Preprocessing.Prenex n) →
    Ps (.iff (PF (Yasuhara.Preprocessing.combine op p q)) (joinF op (PF p) (PF q)))
  | _, .matrix p, q => matrixJoin op p q
  | _, .ex p, q => by
    have h := prefixJoin op p (q.rename Fin.succ)
    rw [← renamedPrefix Fin.succ q] at h
    exact iff_trans (ex_congr (iff_trans h (joinSwap op _ _)))
      (iff_trans (pullEx op (PF q) (PF p)) (joinSwap op _ _))
  | _, .all p, q => by
    have h := prefixJoin op p (q.rename Fin.succ)
    rw [← renamedPrefix Fin.succ q] at h
    exact iff_trans (all_congr (iff_trans h (joinSwap op _ _)))
      (iff_trans (pullAll op (PF q) (PF p)) (joinSwap op _ _))

theorem splitIff {n : ℕ} (a b : S n) : Ps (.iff (.iff a b) (.conj (.imp a b) (.imp b a))) := by
  apply Third.closeEquiv
  intro Δ
  exact ⟨fun h => h.iffForward.andIntro h.iffBackward, fun h => h.andLeft.iffIntro h.andRight⟩

theorem prenexProof {n : ℕ} (f : Formula n) : Ps (.iff (Driver.F f) (PF (Yasuhara.Preprocessing.prenex f))) := by
  induction f with
  | atom a => exact iff_refl _ _
  | top => exact iff_refl _ _
  | bot => exact iff_refl _ _
  | neg p ih => exact iff_trans (neg_congr ih) (negateProof _)
  | conj p q hp hq => exact iff_trans (and_congr hp hq) (iff_symm (prefixJoin .conj _ _))
  | disj p q hp hq => exact iff_trans (or_congr hp hq) (iff_symm (prefixJoin .disj _ _))
  | imp p q hp hq =>
    exact iff_trans (Driver.impExpansion _ _) (iff_trans
      (or_congr (iff_trans (neg_congr hp) (negateProof _)) hq) (iff_symm (prefixJoin .disj _ _)))
  | iff p q hp hq =>
    have ab := iff_trans (Driver.impExpansion (Driver.F p) (Driver.F q)) (iff_trans
      (or_congr (iff_trans (neg_congr hp) (negateProof _)) hq) (iff_symm (prefixJoin .disj _ _)))
    have ba := iff_trans (Driver.impExpansion (Driver.F q) (Driver.F p)) (iff_trans
      (or_congr (iff_trans (neg_congr hq) (negateProof _)) hp) (iff_symm (prefixJoin .disj _ _)))
    exact iff_trans (splitIff _ _) (iff_trans (and_congr ab ba) (iff_symm (prefixJoin .conj _ _)))
  | ex p ih => exact ex_congr ih
  | all p ih => exact all_congr ih

theorem existentialProof : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) → (b : Bool) →
    Ps (.iff (if b then .neg (PF p) else PF p) (EF (Yasuhara.Preprocessing.toExistential p b)))
  | _, .matrix q, b => by
    have h := normalize_derivation q b
    rw [dnfFormula_render, ← Driver.embedCore] at h
    exact h
  | _, .ex p, false => ex_congr (existentialProof p false)
  | _, .ex p, true => neg_congr (ex_congr (existentialProof p false))
  | _, .all p, false => iff_trans (all_not_exists_not _ _) (neg_congr (ex_congr (existentialProof p true)))
  | _, .all p, true => iff_trans (negAll _) (ex_congr (existentialProof p true))

theorem preprocessProof {n : ℕ} (f : Formula n) :
    Ps (.iff (Driver.F f) (Driver.F (Yasuhara.Preprocessing.preprocess f))) := iff_trans (prenexProof f) (existentialProof _ false)

theorem historicalElimination {n : ℕ} (f : Formula n) :
    Ps (.iff (Original.expand f) (Original.expand (Yasuhara.Step9.embedQF (Yasuhara.Preprocessing.eliminate f)))) :=
  iff_trans (preprocessProof f) (Driver.finishProof (Yasuhara.Preprocessing.preprocess f))

theorem historicalContext {m n : ℕ} (c : Context m n) (f : Formula n) :
    Ps (.iff (Original.expand (c.plug f))
      (Original.expand (c.plug (Yasuhara.Step9.embedQF (Yasuhara.Preprocessing.eliminate f))))) :=
  context_congr c _ _ (historicalElimination f)

theorem historicalCertificate {n : ℕ} (f : Formula n) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (Original.expand f) (Original.expand (Yasuhara.Step9.embedQF (Yasuhara.Preprocessing.eliminate f)))) c = true :=
  certificate_of_derivation (historicalElimination f)

theorem originalRoundTrip {n : ℕ} (f : Original.Syntax n) : Original.expand (Original.toCore f) = f := by
  induction f <;> simp_all only [Original.toCore, Original.expand, Original.expandAtom]

theorem originalHistorical {n : ℕ} (f : Original.Syntax n) :
    Ps (.iff f (Driver.Q (Yasuhara.Preprocessing.eliminate (Original.toCore f)))) := by
  simpa only [originalRoundTrip] using historicalElimination (Original.toCore f)

theorem originalExpanded {n : ℕ} (f : Original.Syntax n) :
    Ps (.iff f (Yasuhara.OriginalRoute.expanded f)) := by
  let q := Yasuhara.Iteration.eliminate (Original.toCore f)
  have h : Ps (.iff f (Driver.Q q)) := by
    simpa only [Driver.F, originalRoundTrip] using Driver.finishProof (Original.toCore f)
  have d := step1_derivation q
  rw [← Driver.embedCore, dnfFormula_render] at d
  exact iff_trans h d

end Historical
end YuTong.Presburger.PsDerivations
