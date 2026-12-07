module

public import PsBoundsAndGuards

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsDerivations
namespace Sixth

abbrev H {n : ℕ} (Δ : List (S n)) (A : S n) := Third.Holds Δ A
abbrev T {n : ℕ} : S n := .eq .zero .zero
abbrev lift {n : ℕ} (s : Term n) := Original.liftTerm s
abbrev valAt {n : ℕ} (k : ℕ) (x s : Term n) := (Term.scale k x).add s

def optTest {α : Type} {n : ℕ} (o : Option α) (f : α → S n) (tail : S n) : S n :=
  match o with
  | none => tail
  | some a => .conj (f a) tail

def atTerm {n : ℕ} (k : ℕ) (s : Term n) (u l : Option (Term n))
    (c : Option Yasuhara.Step3.Constraint) (x : Term n) : S n :=
  optTest u (Original.less (valAt k x s)) (optTest l (fun r => Original.less r (valAt k x s))
    (optTest c (fun z => Solver.atom x z.modulus z.coefficient z.residue) T))

def body {n : ℕ} (k : ℕ) (s : Term n) (u l : Option (Term n)) (c : Option Yasuhara.Step3.Constraint) :
    S (n+1) := atTerm k (lift s) (u.map lift) (l.map lift) c (.var 0)

abbrev E {n : ℕ} (k : ℕ) (s : Term n) (u l : Option (Term n)) (c : Option Yasuhara.Step3.Constraint) :=
  Original.Syntax.ex (body k s u l c)

theorem renderBody {n : ℕ} (b : Yasuhara.Step5.Body n) :
    Original.expand b.render = body b.coefficient b.residual b.upper b.lower b.congruence := by
  rcases b with ⟨k, hk, s, u, l, c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem substAt {n m : ℕ} (σ : Fin n → Term m) (k : ℕ) (s : Term n)
    (u l : Option (Term n)) (c : Option Yasuhara.Step3.Constraint) (x : Term n) :
    PsArithmetic.subst σ (atTerm k s u l c x) =
      atTerm k (PsArithmetic.substTerm σ s) (u.map (PsArithmetic.substTerm σ))
        (l.map (PsArithmetic.substTerm σ)) c (PsArithmetic.substTerm σ x) := by
  cases u <;> cases l <;> cases c <;>
    simp only [atTerm, optTest, Solver.atom, Option.map, valAt, T, PsArithmetic.subst,
      subst_less, subst_congruent, PsArithmetic.substTerm, substTerm_scale, substTerm_numeral]

theorem instanceBody {n : ℕ} (k : ℕ) (s : Term n) (u l : Option (Term n))
    (c : Option Yasuhara.Step3.Constraint) (w : Term n) :
    PsArithmetic.instantiate (body k s u l c) w = atTerm k s u l c w := by
  unfold PsArithmetic.instantiate body
  rw [substAt]
  cases u <;> cases l <;> simp only [Option.map, lift, Original.liftTerm, substTerm_lift_instance] <;> rfl

theorem liftE {n : ℕ} (k : ℕ) (s : Term n) (u l : Option (Term n)) (c : Option Yasuhara.Step3.Constraint) :
    PsLogic.liftFormula (E k s u l c) = E k (lift s) (u.map lift) (l.map lift) c := by
  unfold PsLogic.liftFormula E
  simp only [PsArithmetic.subst, body, substAt]
  have shift (t : Term n) :
      PsArithmetic.substTerm (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ))
        (t.rename Fin.succ) = (t.rename Fin.succ).rename Fin.succ := by
    rw [PsOpenAxioms.substTerm_shift_lift (fun i : Fin n => Term.var i.succ) t,
      substTerm_varRename Fin.succ t]
  cases u <;> cases l <;> simp only [Option.map, lift, Original.liftTerm, shift] <;> rfl

theorem witness {n : ℕ} {Δ : List (S n)} (k : ℕ) (s : Term n) (u l : Option (Term n))
    (c : Option Yasuhara.Step3.Constraint) (w : Term n) (h : H Δ (atTerm k s u l c w)) :
    H Δ (E k s u l c) := by
  have hi := exists_intro PsCalculus.PsTheory (body k s u l c) w
  rw [instanceBody] at hi
  exact .mp (.known hi) h

theorem trueH {n : ℕ} {Δ : List (S n)} : H Δ T := .known (PsCalculus.term_reflexivity _ _)

theorem zeroVal {n : ℕ} (k : ℕ) (s : Term n) : Ps (.eq (valAt k .zero s) s) :=
  eq_trans (add_right_congr (scale_zero n k) s) (zero_add s)

theorem oneVal {n : ℕ} (x s : Term n) : Ps (.eq (valAt 1 x s) (.add x s)) :=
  add_right_congr (scale_one x) s

theorem dropWeight {n : ℕ} {Δ : List (S n)} {k : ℕ} {x s t : Term n}
    (h : H Δ (Original.less (valAt k x s) t)) : H Δ (Original.less s t) :=
  Local.mp (.known (less_drop_add s (Term.scale k x) t))
    (h.lessTransport (.known (add_comm _ _)) (.known (PsCalculus.term_reflexivity _ _)))

theorem belowScale {n : ℕ} {Δ : List (S n)} (k : ℕ) (hk : 0 < k) {l x : Term n}
    (h : H Δ (Original.less l x)) : H Δ (Original.less l (Term.scale k x)) := by
  cases k with
  | zero => omega
  | succ k =>
    have j := Local.mp (.known (less_extend_add l x (Term.scale k x))) h
    exact j.lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known (add_comm _ _))

theorem belowVal {n : ℕ} {Δ : List (S n)} (k : ℕ) (hk : 0 < k) {l x : Term n} (s : Term n)
    (h : H Δ (Original.less l x)) : H Δ (Original.less l (valAt k x s)) :=
  Local.mp (.known (less_extend_add l (Term.scale k x) s)) (belowScale k hk h)

theorem period {n : ℕ} {Δ : List (S n)} (c : Yasuhara.Step3.Constraint) (a q : Term n)
    (h : H Δ (Solver.atom a c.modulus c.coefficient c.residue)) :
    H Δ (Solver.atom (.add a (Term.scale c.modulus q)) c.modulus c.coefficient c.residue) :=
  (Solver.LocalScale (Local.known (congruent_add_multiple c.modulus a q)) c.coefficient).congrTrans h

theorem periodicWitness {n : ℕ} {Δ : List (S n)} (c : Yasuhara.Step3.Constraint)
    (l a : Term n) : H Δ (Original.less l (.add a (Term.scale c.modulus (.succ l)))) := by
  have h : H Δ (Original.less l (Term.scale c.modulus (.succ l))) :=
    belowScale c.modulus c.modulus_pos (.known (less_successor l))
  exact (Local.mp (.known (less_extend_add _ _ a)) h).lessTransport
    (.known (PsCalculus.term_reflexivity _ _)) (.known (add_comm _ _))

theorem numeralSolution {n : ℕ} (c : Yasuhara.Step3.Constraint)
    (ok : Yasuhara.Step3.solvable c.modulus c.coefficient c.residue = true) :
    ∃ a, Ps (Solver.atom (Term.numeral (n := n) a) c.modulus c.coefficient c.residue) := by
  change (List.range c.modulus).any (fun a => decide (Cong c.modulus (c.coefficient * a) c.residue)) = true at ok
  obtain ⟨a, _, ht⟩ := List.any_eq_true.mp ok
  have he : Cong c.modulus (c.coefficient * a) c.residue := by simpa using ht
  exact ⟨a, ((Local.known (Solver.numeralYes n _ _ _ he)).congrTransport
    (.known (eq_symm (scale_numeral n c.coefficient a))) (.known (PsCalculus.term_reflexivity _ _)) :
      H [] _).close⟩

theorem noUpper {n : ℕ} (k : ℕ) (hk : 0 < k) (s : Term n) (l : Option (Term n)) :
    Ps (E k s none l none) := by
  cases l with
  | none => exact (witness k s none none none .zero (trueH (Δ := []))).close
  | some r =>
    exact (witness k s none (some r) none (.succ r)
      ((belowVal k hk s (.known (less_successor r))).andIntro trueH) : H [] _).close

theorem tested {n : ℕ} (k : ℕ) (hk : 0 < k) (s : Term n) (l : Option (Term n))
    (c : Yasuhara.Step3.Constraint) :
    Ps (.iff (E k s none l (some c)) (dnfFormula (Yasuhara.Step6.testCongruence c))) := by
  cases ok : Yasuhara.Step3.solvable c.modulus c.coefficient c.residue with
  | false =>
    have hn := Solver.rejected (Term.var (n := n+1) 0) c.modulus c.coefficient c.residue c.modulus_pos
      (by simp [ok])
    have hb : Ps (.neg (body k s none l (some c))) := by
      let B := body k s none l (some c)
      have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
      have hc : H [B] (Solver.atom (.var 0) c.modulus c.coefficient c.residue) := by
        cases l with
        | none => exact h.andLeft
        | some r => exact h.andRight.andLeft
      exact (Local.negIntro hc (.known hn)).close
    simp only [Yasuhara.Step6.testCongruence, ok, Bool.false_eq_true, ite_false]
    change Ps (.iff (.ex (body k s none l (some c))) Solver.bot)
    exact Solver.denied (not_exists_of_body _ hb)
  | true =>
    obtain ⟨a, ha⟩ := numeralSolution (n := n) c ok
    have hx : Ps (E k s none l (some c)) := by
      cases l with
      | none =>
        exact (witness k s none none (some c) (Term.numeral a)
          ((Local.known ha).andIntro trueH) : H [] _).close
      | some r =>
        let x := Term.add (Term.numeral (n := n) a) (Term.scale c.modulus (.succ r))
        have hl : H [] (Original.less r (valAt k x s)) := belowVal k hk s (periodicWitness c r _)
        have hc := period (Δ := []) c (Term.numeral a) (.succ r) (.known ha)
        exact (witness k s none (some r) (some c) x (hl.andIntro (hc.andIntro trueH))).close
    simpa only [Yasuhara.Step6.testCongruence, ok, ite_true] using
      Solver.bothKnown hx (PsCalculus.provable_mp (iff_backward (dnf_top _ n)) (PsCalculus.term_reflexivity _ _))

theorem upperOnly {n : ℕ} (k : ℕ) (s u : Term n) :
    Ps (.iff (E k s (some u) none none) (Original.less s u)) := by
  apply iff_intro
  · apply exists_elim (body k s (some u) none none) (Original.less s u)
    rw [lift_less]
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (body k s (some u) none none)
    exact (dropWeight (k := k) (x := .var 0) h.andLeft).deduct.close
  · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (Original.less s u)
    have hu := h.lessTransport (.known (eq_symm (zeroVal k s))) (.known (PsCalculus.term_reflexivity _ _))
    exact (witness k s (some u) none none .zero (hu.andIntro trueH)).deduct.close

theorem shifted {n : ℕ} (k : ℕ) (s u : Term n) (c : Yasuhara.Step3.Constraint) :
    Ps (.iff (E k s (some u) none (some c))
      (E k (.succ s) (some (.succ u)) (some .zero) (some c))) := by
  apply ex_congr
  let v := valAt k (Term.var (n := n+1) 0) (lift s)
  have he := PsOpenAxioms.p5_terms_provable (Term.scale k (Term.var (n := n+1) 0)) (lift s)
  have hu := iff_trans (less_left_congr he (.succ (lift u))) (less_successor_successor v (lift u))
  have hz := PsCalculus.provable_mp (iff_backward (less_right_congr he .zero)) (zero_less_successor v)
  apply Third.closeEquiv
  intro Δ
  constructor
  · intro h
    exact (Local.mp (.known (iff_backward hu)) h.andLeft).andIntro ((Local.known hz).andIntro h.andRight)
  · intro h
    exact (Local.mp (.known (iff_forward hu)) h.andLeft).andIntro h.andRight.andRight

/-- An additive image equation whose witness can be reused in an interval. -/
def hitBody {n : ℕ} (k : ℕ) (s y : Term n) : S (n+1) :=
  .eq (valAt k (.var 0) (lift s)) (lift y)

theorem hitInstance {n : ℕ} (k : ℕ) (s y : Term n) (w : Term (n+1)) :
    PsArithmetic.instantiate
      (PsArithmetic.subst (PsArithmetic.liftSubst (fun i : Fin n => Term.var i.succ)) (hitBody k s y)) w =
      .eq (valAt k w (lift s)) (lift y) := by
  rw [PsOpenAxioms.instantiate_liftSubst]
  have he (z : Term n) :
      PsArithmetic.substTerm (Fin.cases w (fun i : Fin n => Term.var i.succ)) (lift z) = lift z := by
    unfold lift Original.liftTerm
    rw [PsOpenAxioms.substTerm_after_rename]
    exact substTerm_varRename Fin.succ z
  simp only [hitBody, valAt, PsArithmetic.subst, PsArithmetic.substTerm, substTerm_scale, he]
  rfl

theorem lessHit {n : ℕ} (s y : Term n) :
    Ps (.imp (Original.less s y) (.ex (hitBody 1 s y))) := by
  let w : Term (n+1) := .succ (.var 0)
  apply exists_map (lessBody s y) (hitBody 1 s y) w
  rw [hitInstance]
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (lessBody s y)
  have he := eq_trans (oneVal w (lift s)) (add_comm w (lift s))
  exact ((Local.known he).eqTrans h).deduct.close

theorem zeroPart {n : ℕ} {Δ : List (S n)} {a b : Term n}
    (h : H Δ (.eq .zero (.add a b))) : H Δ (.eq a .zero) := by
  have d : H Δ (.disj (.eq (.add a b) a) (Original.less a (.add a b))) := .known (addition_dichotomy a b)
  apply d.orElim
  · exact ((h.push _).eqTrans (Local.here _)).eqSymm
  · have bad := (Local.here (Original.less a (.add a b))).lessTransport
      (.known (PsCalculus.term_reflexivity _ a)) (h.eqSymm.push _)
    exact bad.explode (.known (not_less_zero a)) _

theorem imageHit {n : ℕ} (k : ℕ) (s y : Term n) :
    Ps (.imp (Original.congruent k y .zero) (.ex (hitBody k s (.add y s)))) := by
  apply exists_map (congrBody k y .zero) (hitBody k s (.add y s)) (.var 0)
  rw [hitInstance]
  let a := lift y
  let m := Term.scale k (Term.var (n := n+1) 0)
  let D : S (n+1) := .disj (.eq a (.add .zero m)) (.eq .zero (.add a m))
  have d := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) D
  have he : H [D] (.eq m a) := by
    apply d.orElim
    · exact ((Local.here (.eq a (.add .zero m))).eqTrans (.known (zero_add m))).eqSymm
    · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := [D]) (.eq .zero (.add a m))
      exact (zeroPart (h.eqTrans (.known (add_comm a m)))).eqTrans (zeroPart h).eqSymm
  exact (he.addRight (lift s)).deduct.close

theorem carry {n : ℕ} {Δ : List (S n)} (k : ℕ) (s l u y : Term n)
    (hit : H Δ (.ex (hitBody k s y))) (hl : H Δ (Original.less l y))
    (hu : H Δ (Original.less y u)) : H Δ (E k s (some u) (some l) none) := by
  let G := Original.Syntax.conj (Original.less y u) (Original.less l y)
  let B := hitBody k s y
  have pair := Local.mp (.known (iff_backward (exists_guard PsCalculus.PsTheory G B))) ((hu.andIntro hl).andIntro hit)
  let C := Original.Syntax.conj (PsLogic.liftFormula G) B
  have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) C
  have guards := h.andLeft
  change H [C] (.conj (PsLogic.liftFormula (Original.less y u)) (PsLogic.liftFormula (Original.less l y))) at guards
  rw [lift_less, lift_less] at guards
  have e : H [C] (.eq (lift y) (valAt k (.var 0) (lift s))) := h.andRight.eqSymm
  have hbody : H [C] (body k s (some u) (some l) none) :=
    (guards.andLeft.lessTransport e (.known (PsCalculus.term_reflexivity _ _))).andIntro
      ((guards.andRight.lessTransport (.known (PsCalculus.term_reflexivity _ _)) e).andIntro trueH)
  exact Local.mp (.known (ex_mono hbody.deduct.close)) pair

theorem unitInterval {n : ℕ} (s l u : Term n) :
    Ps (.iff (E 1 s (some u) (some l) none) (.conj (Original.less (.succ l) u) (Original.less s u))) := by
  apply iff_intro
  · apply exists_elim (body 1 s (some u) (some l) none) _
    let B := body 1 s (some u) (some l) none
    let v := valAt 1 (Term.var (n := n+1) 0) (lift s)
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
    have hl : H [B] (Fourth.leF (.succ (lift l)) v) :=
      Local.mp (.known (iff_backward (less_successor_successor (lift l) v))) h.andRight.andLeft
    have h₁ : H [B] (Original.less (.succ (lift l)) (lift u)) := Fourth.le_lt hl h.andLeft
    have h₂ := dropWeight (k := 1) (x := .var 0) (s := lift s) (t := lift u) h.andLeft
    change Ps (.imp B (.conj (PsLogic.liftFormula (Original.less (.succ l) u))
      (PsLogic.liftFormula (Original.less s u))))
    rw [lift_less, lift_less]
    exact (h₁.andIntro h₂).deduct.close
  · let G := Original.Syntax.conj (Original.less (.succ l) u) (Original.less s u)
    have g := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) G
    have d : H [G] (.disj (Original.less l s) (.neg (Original.less l s))) := .known (excluded_middle _ _)
    apply Local.close
    apply Local.deduct
    apply d.orElim
    · have e := eq_symm (zeroVal 1 s)
      exact witness 1 s (some u) (some l) none .zero
        (((g.andRight.push _).lessTransport (.known e) (.known (PsCalculus.term_reflexivity _ _))).andIntro
        (((Local.here (Original.less l s)).lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known e)).andIntro trueH))
    · have h : H [.neg (Original.less l s), G] (Original.less s (.succ l)) :=
        Local.mp (.known (iff_forward (not_less_upper_successor l s))) (Local.here _)
      exact carry 1 s l u (.succ l) (Local.mp (.known (lessHit s (.succ l))) h)
        (.known (less_successor l)) (g.andLeft.push _)

def imageConstraint (k : ℕ) (hk : 0 < k) : Yasuhara.Step3.Constraint := ⟨1, by decide, k, hk, 0⟩

theorem imageInterval {n : ℕ} (k : ℕ) (hk : 0 < k) (s l u : Term n) :
    Ps (.iff (E k s (some u) (some l) none) (E 1 s (some u) (some l) (some (imageConstraint k hk)))) := by
  apply iff_intro
  · apply exists_elim (body k s (some u) (some l) none) _
    rw [liftE]
    let B := body k s (some u) (some l) none
    let y := Term.scale k (Term.var (n := n+1) 0)
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
    have he := eq_symm (oneVal y (lift s))
    have hc : H [B] (Original.congruent k (Term.scale 1 y) .zero) := Local.congrLeft k (.var 0)
      (.known (eq_trans (scale_one y) (eq_symm (zero_add y))))
    apply Local.close
    apply Local.deduct
    exact witness 1 (lift s) (some (lift u)) (some (lift l)) (some (imageConstraint k hk)) y
      ((h.andLeft.lessTransport (.known he) (.known (PsCalculus.term_reflexivity _ _))).andIntro
        ((h.andRight.andLeft.lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known he)).andIntro
          (hc.andIntro trueH)))
  · apply exists_elim (body 1 s (some u) (some l) (some (imageConstraint k hk))) _
    rw [liftE]
    let B := body 1 s (some u) (some l) (some (imageConstraint k hk))
    let y : Term (n+1) := .var 0
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
    have hc : H [B] (Original.congruent k (Term.scale 1 y) .zero) := h.andRight.andRight.andLeft
    have hd := hc.congrTransport (.known (scale_one y)) (.known (PsCalculus.term_reflexivity _ _))
    have e := oneVal y (lift s)
    exact (carry k (lift s) (lift l) (lift u) (.add y (lift s))
      (Local.mp (.known (imageHit k (lift s) y)) hd)
      (h.andRight.andLeft.lessTransport (.known (PsCalculus.term_reflexivity _ _)) (.known e))
      (h.andLeft.lessTransport (.known e) (.known (PsCalculus.term_reflexivity _ _)))).deduct.close

theorem orBot {n : ℕ} (A : S n) : Ps (.iff (.disj A Solver.bot) A) :=
  iff_trans (iff_intro (disjunction_swap _ _ _) (disjunction_swap _ _ _)) (Third.botOr A)

theorem singletonClause {n : ℕ} (gs : Yasuhara.Clause n) :
    Ps (.iff (dnfFormula [gs]) (clauseFormula gs)) := orBot _

theorem pairDNF {n : ℕ} (a b : Yasuhara.PositiveAtom n) :
    Ps (.iff (dnfFormula [[a,b]]) (.conj (atomFormula a) (atomFormula b))) := by
  apply iff_trans (singletonClause _)
  apply and_congr (iff_refl _ _)
  exact iff_trans (Solver.swap _ _) (Solver.dropKnown (PsCalculus.term_reflexivity _ (.zero : Term n)) _)

def resultF {n : ℕ} : Yasuhara.Step6.Result n → S n
  | .discharged d => dnfFormula d
  | .pending c => .ex (Original.expand c.toBody.render)

theorem normalize {n : ℕ} (b : Yasuhara.Step5.Body n) :
    Ps (.iff (.ex (Original.expand b.render)) (resultF (Yasuhara.Step6.normalize b))) := by
  rw [renderBody]
  rcases b with ⟨k, hk, s, u, l, c⟩
  cases u with
  | none =>
    cases c with
    | none =>
      have out : Ps (dnfFormula ([[]] : Yasuhara.DNF n)) :=
        PsCalculus.provable_mp (iff_backward (dnf_top _ n)) (PsCalculus.term_reflexivity _ _)
      cases l with
      | none => exact Solver.bothKnown (noUpper k hk s none) out
      | some r => exact Solver.bothKnown (noUpper k hk s (some r)) out
    | some z =>
      cases l with
      | none => exact tested k hk s none z
      | some r => exact tested k hk s (some r) z
  | some t =>
    cases l with
    | none =>
      cases c with
      | none => exact iff_trans (upperOnly k s t) (iff_symm (dnf_single_atom _ (.lt s t)))
      | some z =>
        change Ps (.iff (E k s (some t) none (some z)) (.ex (Original.expand _)))
        rw [renderBody]
        exact shifted k s t z
    | some r =>
      cases c with
      | some z =>
        change Ps (.iff (E k s (some t) (some r) (some z)) (.ex (Original.expand _)))
        rw [renderBody]
        exact iff_refl _ _
      | none =>
        by_cases h : k = 1
        · subst k
          change Ps (.iff (E 1 s (some t) (some r) none) (dnfFormula [[.lt (.succ r) t, .lt s t]]))
          exact iff_trans (unitInterval s r t) (iff_symm (pairDNF (.lt (.succ r) t) (.lt s t)))
        · simp only [Yasuhara.Step6.normalize, h, ite_false, resultF, renderBody]
          exact imageInterval k hk s r t

abbrev pendingF {n : ℕ} (bs : List (Yasuhara.Step5.Branch n)) :=
  Original.expand (Yasuhara.Step5.pendingFormula bs)

theorem independentF {n : ℕ} (d : Yasuhara.DNF n) :
    Original.expand (Yasuhara.Step5.independentFormula d) = dnfFormula d := by
  induction d with
  | nil => rfl
  | cons g d ih => exact congrArg₂ Original.Syntax.disj (clauseFormula_render g).symm ih

theorem pendingAppend {n : ℕ} (a b : List (Yasuhara.Step5.Branch n)) :
    Ps (.iff (pendingF (a ++ b)) (.disj (pendingF a) (pendingF b))) := by
  induction a with
  | nil => exact iff_symm (Third.botOr _)
  | cons br a ih =>
    exact iff_trans (or_congr (iff_refl _ (Original.expand br.render)) ih) (Fifth.groupPending _ _ _)

abbrev outF {n : ℕ} (o : Yasuhara.Step6.Output n) :=
  Original.Syntax.disj (pendingF (o.pending.map Yasuhara.Step6.Branch.toStep5)) (dnfFormula o.independent)

theorem rendered {n : ℕ} (o : Yasuhara.Step6.Output n) : Original.expand (Yasuhara.Step6.render o) = outF o :=
  congrArg (Original.Syntax.disj (pendingF (o.pending.map Yasuhara.Step6.Branch.toStep5))) (independentF o.independent)

theorem unshuffle {n : ℕ} (A B C D : S n) :
    Ps (.iff (.disj (.disj A B) (.disj C D)) (.disj (.disj A C) (.disj B D))) :=
  iff_trans (iff_symm (Fifth.groupPending A B (.disj C D)))
    (iff_trans (or_congr (iff_refl _ A) (Fifth.groupIndependent B C D)) (Fifth.groupPending A C (.disj B D)))

theorem merge {n : ℕ} (a b : Yasuhara.Step6.Output n) :
    Ps (.iff (outF (Yasuhara.Step6.Output.merge a b)) (.disj (outF a) (outF b))) := by
  simp only [outF, Yasuhara.Step6.Output.merge, List.map_append]
  exact iff_trans (or_congr (pendingAppend _ _) (dnf_append _ _ _)) (unshuffle _ _ _ _)

theorem prefixed {n : ℕ} (gs : Yasuhara.Clause n) (d : Yasuhara.DNF n) :
    Ps (.iff (dnfFormula (d.map (fun g => gs ++ g))) (.conj (clauseFormula gs) (dnfFormula d))) := by
  have hd := dnf_distribute PsCalculus.PsTheory [gs] d
  simpa only [Yasuhara.distribute, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    iff_trans hd (and_congr (singletonClause gs) (iff_refl _ _))

theorem attach {n : ℕ} (g : Yasuhara.Clause n) (r : Yasuhara.Step6.Result n) :
    Ps (.iff (outF (Yasuhara.Step6.attach g r)) (.conj (clauseFormula g) (resultF r))) := by
  cases r with
  | discharged d => exact iff_trans (Third.botOr _) (prefixed g d)
  | pending c =>
    let B := Original.Syntax.conj (Original.expand (Yasuhara.Step5.guardsFormula g))
      (.ex (Original.expand c.toBody.render))
    change Ps (.iff (.disj (.disj B Solver.bot) Solver.bot) _)
    rw [clauseFormula_render]
    exact iff_trans (orBot _) (orBot B)

theorem branch {n : ℕ} (b : Yasuhara.Step5.Branch n) :
    Ps (.iff (Original.expand b.render) (outF (Yasuhara.Step6.processBranch b))) := by
  apply iff_trans _ (iff_symm (attach b.guards (Yasuhara.Step6.normalize b.body)))
  rw [clauseFormula_render]
  exact and_congr (iff_refl _ _) (normalize b.body)

theorem branches {n : ℕ} (bs : List (Yasuhara.Step5.Branch n)) :
    Ps (.iff (pendingF bs) (outF (Yasuhara.Step6.processBranches bs))) := by
  induction bs with
  | nil => exact iff_symm (Third.botOr _)
  | cons b bs ih => exact iff_trans (or_congr (branch b) ih) (iff_symm (merge _ _))

theorem stage {n : ℕ} (o : Yasuhara.Step5.Output n) :
    Ps (.iff (Original.expand o.render) (Original.expand (Yasuhara.Step6.render (Yasuhara.Step6.step6 o)))) := by
  rw [rendered]
  apply iff_trans _ (iff_symm (merge (Yasuhara.Step6.processBranches o.pending) ⟨[], o.independent⟩))
  change Ps (.iff (.disj (pendingF o.pending) (Original.expand (Yasuhara.Step5.independentFormula o.independent))) _)
  rw [independentF]
  exact or_congr (branches _) (iff_symm (Third.botOr _))

theorem firstSix {n : ℕ} (q : QF (n+1)) :
    Ps (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
      (Original.expand (Yasuhara.Step6.render (Yasuhara.Step6.firstSix q)))) :=
  iff_trans (Fifth.firstFive q) (stage _)

theorem contextProof {n m : ℕ} (c : Context m n) (q : QF (n+1)) :
    Ps (.iff (Original.expand (c.plug (.ex (ComputabilityFoundation.qfToCore q))))
      (Original.expand (c.plug (Yasuhara.Step6.render (Yasuhara.Step6.firstSix q))))) :=
  context_congr c _ _ (firstSix q)

theorem certificate {n : ℕ} (q : QF (n+1)) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify
      (.iff (.ex (Original.expand (ComputabilityFoundation.qfToCore q)))
        (Original.expand (Yasuhara.Step6.render (Yasuhara.Step6.firstSix q)))) c = true :=
  certificate_of_derivation (firstSix q)

end Sixth
end YuTong.Presburger.PsDerivations
