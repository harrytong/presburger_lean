module

public import PsNormalizationDerivations

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsDerivations
namespace Solver

def bot {n : ℕ} : S n := .neg (.eq .zero .zero)
def atom {n : ℕ} (x : Term n) (N k m : ℕ) : S n :=
  Original.congruent N (Term.scale k x) (Term.numeral m)
def raw {n : ℕ} (x : Term n) (N : ℕ) : Option (ℕ × ℕ) → S n
  | none => bot
  | some (k,m) => atom x N k m
def result {n : ℕ} (x : Term n) : Option Yasuhara.Step3.Constraint → S n
  | none => bot
  | some c => atom x c.modulus c.coefficient c.residue
def system {n : ℕ} (x : Term n) : List Yasuhara.Step3.Constraint → S n
  | [] => .eq .zero .zero
  | c :: cs => .conj (result x (some c)) (system x cs)

theorem botElim {n} {Δ : List (S n)} (h : Local PsCalculus.PsTheory Δ bot) (A : S n) :
    Local PsCalculus.PsTheory Δ A :=
  (Local.known (PsCalculus.term_reflexivity _ .zero)).explode h A

theorem denied {n} {A : S n} (h : Ps (.neg A)) : Ps (.iff A bot) := by
  apply iff_intro
  · exact ((Local.here (Γ := PsCalculus.PsTheory) (Δ := []) A).explode (.known h) bot).deduct.close
  · exact (botElim (Local.here (Δ := []) bot) A).deduct.close

theorem bothKnown {n} {A B : S n} (ha : Ps A) (hb : Ps B) : Ps (.iff A B) :=
  iff_intro ((Local.known hb : Local _ [A] B).deduct.close)
    ((Local.known ha : Local _ [B] A).deduct.close)

theorem swap {n} (A B : S n) : Ps (.iff (.conj A B) (.conj B A)) := by
  have f (X Y : S n) : Ps (.imp (.conj X Y) (.conj Y X)) := by
    have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.conj X Y)
    exact (h.andRight.andIntro h.andLeft).deduct.close
  exact iff_intro (f A B) (f B A)

theorem dropKnown {n} {A : S n} (h : Ps A) (B : S n) : Ps (.iff (.conj A B) B) := by
  have u := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.conj A B)
  have v := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) B
  exact iff_intro u.andRight.deduct.close ((Local.known h).andIntro v).deduct.close

theorem dropDenied {n} {A : S n} (h : Ps (.neg A)) (B : S n) : Ps (.iff (.conj A B) bot) := by
  have u := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.conj A B)
  exact denied (Local.negIntro u.andLeft (.known h)).close

/-- The explicit witness is the quotient in m = (m % N) + N * (m / N). -/
theorem numeralRemainder (n N m : ℕ) :
    Ps (Original.congruent N (Term.numeral (n := n) m) (Term.numeral (m%N))) := by
  have e := eq_trans (add_left_congr (scale_numeral n N (m/N)) (Term.numeral (m%N)))
    (numeral_add n (m%N) (N*(m/N)))
  rw [Nat.mod_add_div] at e
  exact (Local.congrLeft N (Term.numeral (m/N)) (.known (eq_symm e)) : Local _ [] _).close

theorem numeralYes (n N a b : ℕ) (h : Cong N a b) :
    Ps (Original.congruent N (Term.numeral (n := n) a) (Term.numeral b)) := by
  have u := numeralRemainder n N a
  change a%N = b%N at h
  rw [h] at u
  exact congruent_trans u ((Local.known (numeralRemainder n N b) : Local _ [] _).congrSymm.close)

theorem numeralNo (n N a b : ℕ) (hp : 0<N) (h : ¬ Cong N a b) :
    Ps (.neg (Original.congruent N (Term.numeral (n := n) a) (Term.numeral b))) := by
  let A := Original.congruent N (Term.numeral (n := n) a) (Term.numeral b)
  have u := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) A
  have j : Local PsCalculus.PsTheory [A] (Original.congruent N (Term.numeral (a%N)) (Term.numeral (b%N))) :=
    ((Local.known (numeralRemainder n N a)).congrSymm.congrTrans u).congrTrans (.known (numeralRemainder n N b))
  exact (Local.negIntro j (.known (not_congruent_distinct_residues n N _ _ hp
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h))).close

/-- Keep the second equation while replacing b*x by its residue in the first. -/
theorem subtract {n} (x : Term n) (N a r b s : ℕ) (hp : 0<N) (hab : b≤a) :
    Ps (.iff (.conj (atom x N a r) (atom x N b s))
      (.conj (atom x N (a-b) (r+(N-1)*s)) (atom x N b s))) := by
  let u := Term.scale (a-b) x
  let v := Term.scale b x
  let R : Term n := Term.numeral r
  let T : Term n := Term.numeral s
  have hsplit := eq_trans (scale_difference x a b hab) (add_comm v u)
  have e := eq_trans (add_left_congr (scale_numeral n (N-1) s) R) (numeral_add n r ((N-1)*s))
  have move := iff_trans (congruent_move_residual N hp u T R) (congruent_right_congr N e u)
  have changeFirst {Δ : List (S n)} (hb : Local PsCalculus.PsTheory Δ (atom x N b s)) :
      Local PsCalculus.PsTheory Δ (.iff (atom x N a r) (atom x N (a-b) (r+(N-1)*s))) := by
    have hadd := Local.mp (.known (iff_backward (congruent_add_left N u v T))) hb
    have mid := Local.mp (.known (congruent_left_transport N (.add u v) (.add u T) R)) hadd
    have f := iff_forward (congruent_left_congr N hsplit R)
    have g := iff_backward (congruent_left_congr N hsplit R)
    apply Local.iffIntro
    · apply Local.deduct
      exact .mp (.known (iff_forward move)) (.mp (mid.iffForward.push _) (.mp (.known f) (Local.here _)))
    · apply Local.deduct
      exact .mp (.known g) (.mp (mid.iffBackward.push _) (.mp (.known (iff_backward move)) (Local.here _)))
  apply iff_intro
  · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.conj (atom x N a r) (atom x N b s))
    exact ((Local.mp (changeFirst h.andRight).iffForward h.andLeft).andIntro h.andRight).deduct.close
  · have h := Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (.conj (atom x N (a-b) (r+(N-1)*s)) (atom x N b s))
    exact ((Local.mp (changeFirst h.andRight).iffBackward h.andLeft).andIntro h.andRight).deduct.close

theorem reduce {n} (x : Term n) (N : ℕ) (hp : 0<N) (fuel a r b s : ℕ) (hf : a+b<fuel) :
    Ps (.iff (.conj (atom x N a r) (atom x N b s)) (raw x N (Yasuhara.Step3.reducePair fuel N a r b s))) := by
  induction fuel generalizing a r b s with
  | zero => omega
  | succ f ih =>
    by_cases ha : a=0
    · subst a
      by_cases hz : Cong N 0 r
      · have he : Yasuhara.Step3.reducePair (f+1) N 0 r b s = some (b,s) := by
          simp [Yasuhara.Step3.reducePair, hz]
        rw [he]
        exact dropKnown (numeralYes n N 0 r hz) (atom x N b s)
      · have he : Yasuhara.Step3.reducePair (f+1) N 0 r b s = none := by
          simp [Yasuhara.Step3.reducePair, hz]
        rw [he]
        exact dropDenied (numeralNo n N 0 r hp hz) (atom x N b s)
    · by_cases hb : b=0
      · subst b
        by_cases hz : Cong N 0 s
        · simp only [Yasuhara.Step3.reducePair, ite_eq_right ha, ite_eq_left hz, raw]
          exact iff_trans (swap _ _) (dropKnown (numeralYes n N 0 s hz) _)
        · simp only [Yasuhara.Step3.reducePair, ite_eq_right ha, ite_eq_right hz, raw]
          exact iff_trans (swap _ _) (dropDenied (numeralNo n N 0 s hp hz) _)
      · by_cases hle : b≤a
        · simp only [Yasuhara.Step3.reducePair, ite_eq_right ha, ite_eq_right hb, ite_eq_left hle]
          exact iff_trans (subtract x N a r b s hp hle) (ih _ _ _ _ (by omega))
        · simp only [Yasuhara.Step3.reducePair, ite_eq_right ha, ite_eq_right hb, ite_eq_right hle]
          exact iff_trans (swap _ _) (iff_trans (subtract x N b s a r hp (by omega))
            (iff_trans (swap _ _) (ih _ _ _ _ (by omega))))

theorem scaledAtom {n} (x : Term n) (N k m d : ℕ) (hd : 0<d) :
    Ps (.iff (atom x N k m) (atom x (d*N) (d*k) (d*m))) :=
  iff_trans (iff_symm (congruent_scale_cancel d hd N (Term.scale k x) (Term.numeral m)))
    (congruent_congr (d*N) (scale_product x d k) (scale_numeral n d m))

theorem pair {n} (x : Term n) (c d : Yasuhara.Step3.Constraint) :
    Ps (.iff (.conj (result x (some c)) (result x (some d)))
      (raw x (c.modulus*d.modulus) (Yasuhara.Step3.pairRaw c d))) := by
  have hc := scaledAtom x c.modulus c.coefficient c.residue d.modulus d.modulus_pos
  rw [Nat.mul_comm d.modulus c.modulus] at hc
  exact iff_trans (and_congr hc (scaledAtom x d.modulus d.coefficient d.residue c.modulus c.modulus_pos))
    (reduce x _ (Nat.mul_pos c.modulus_pos d.modulus_pos) _ _ _ _ _ (Nat.lt_succ_self _))

theorem LocalScale {n} {Δ : List (S n)} {N : ℕ} {x y : Term n}
    (h : Local PsCalculus.PsTheory Δ (Original.congruent N x y)) : (k : ℕ) →
    Local PsCalculus.PsTheory Δ (Original.congruent N (Term.scale k x) (Term.scale k y))
  | 0 => .known (congruent_refl N .zero)
  | k+1 => .mp (.mp (.known (congruent_addition N _ _ x y)) (LocalScale h k)) h

theorem rejected {n} (x : Term n) (N k m : ℕ) (hp : 0<N) (h : Yasuhara.Step3.solvable N k m ≠ true) :
    Ps (.neg (atom x N k m)) := by
  let A := atom x N k m
  have cover : Local PsCalculus.PsTheory [A] (residueFormula N hp x) := .known (congruent_residue_cover N hp x)
  apply Local.close
  apply Local.negIntro (B := Original.Syntax.eq (.zero : Term n) .zero)
  · exact .known (PsCalculus.term_reflexivity _ _)
  · apply cover.dnfCases
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    let C := clauseFormula [Yasuhara.PositiveAtom.cong N hp x (Term.numeral j)]
    have hj' : j<N := List.mem_range.mp hj
    have hn : ¬Cong N (k*j) m := by
      intro hv
      apply h
      exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj', by simpa using hv⟩
    have u : Local PsCalculus.PsTheory [C,A] (Original.congruent N x (Term.numeral j)) := (Local.here C).andLeft
    have v := (LocalScale u k).congrTransport (.known (PsCalculus.term_reflexivity _ _)) (.known (scale_numeral n k j))
    exact (v.congrSymm.congrTrans ((Local.here A).push C)).explode (.known (numeralNo n N _ _ hp hn)) _

theorem unit {n} (x : Term n) : Ps (result x (some Yasuhara.Step3.Constraint.unitConstraint)) := congruent_one _ _

theorem finishProof {n} (x : Term n) (N : ℕ) (hp : 0<N) (p : Option (ℕ × ℕ)) :
    Ps (.iff (raw x N p) (result x (Yasuhara.Step3.finish N hp p))) := by
  rcases p with _ | ⟨k,m⟩
  · exact iff_refl _ _
  · cases k with
    | zero =>
      by_cases h : Cong N 0 m
      · simp only [Yasuhara.Step3.finish, ite_eq_left h, raw]
        exact bothKnown (numeralYes n N 0 m h) (unit x)
      · simp only [Yasuhara.Step3.finish, ite_eq_right h, raw]
        exact denied (numeralNo n N 0 m hp h)
    | succ k =>
      by_cases h : Yasuhara.Step3.solvable N (k+1) m = true
      · simp only [Yasuhara.Step3.finish, ite_eq_left h, raw, result, atom]
        exact PsCalculus.provable_mp (congruent_right_transport N (Term.numeral m)
          (Term.numeral (m%N)) (Term.scale (k+1) x)) (numeralRemainder n N m)
      · simp only [Yasuhara.Step3.finish, ite_eq_right h, raw]
        exact denied (rejected x N (k+1) m hp h)

theorem combineProof {n} (x : Term n) (c d : Yasuhara.Step3.Constraint) :
    Ps (.iff (.conj (result x (some c)) (result x (some d))) (result x (Yasuhara.Step3.combine c d))) :=
  iff_trans (pair x c d) (finishProof x _ _ _)

theorem solveProof {n} (x : Term n) (cs : List Yasuhara.Step3.Constraint) :
    Ps (.iff (system x cs) (result x (Yasuhara.Step3.solve cs))) := by
  induction cs with
  | nil => exact bothKnown (PsCalculus.term_reflexivity _ _) (unit x)
  | cons c cs ih =>
    cases h : Yasuhara.Step3.solve cs with
    | none =>
      have hi : Ps (.iff (system x cs) bot) := by simpa only [h,result] using ih
      have hn : Ps (.neg (bot : S n)) :=
        (Local.negIntro (.known (PsCalculus.term_reflexivity _ (.zero : Term n)))
          (Local.here (Γ := PsCalculus.PsTheory) (Δ := []) (bot : S n))).close
      simp only [system,Yasuhara.Step3.solve,h,Option.bind]
      exact iff_trans (and_congr (iff_refl _ _) hi) (iff_trans (swap _ _) (dropDenied hn _))
    | some d =>
      have hi : Ps (.iff (system x cs) (result x (some d))) := by simpa only [h] using ih
      simp only [system,Yasuhara.Step3.solve,h,Option.bind]
      exact iff_trans (and_congr (iff_refl _ _) hi) (combineProof x c d)

theorem solveCertificate {n} (x : Term n) (cs : List Yasuhara.Step3.Constraint) :
    ∃ c : PsCertificates.Certificate n, PsCertificates.verify (.iff (system x cs) (result x (Yasuhara.Step3.solve cs))) c = true :=
  certificate_of_derivation (solveProof x cs)

/-- Step 3 residue fields rendered through the actual Step 2 positive atom grammar. -/
def renderedAtom {n : ℕ} (c : Yasuhara.Step3.Constraint) : Yasuhara.PositiveAtom (n+1) :=
  (Yasuhara.Step2.NormalAtom.residue (n := n) c.coefficient c.coefficient_pos
    c.modulus c.modulus_pos c.residue).render

theorem systemRender {n : ℕ} (cs : List Yasuhara.Step3.Constraint) :
    clauseFormula (cs.map (renderedAtom (n := n))) = system (.var (0 : Fin (n+1))) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact congrArg (Original.Syntax.conj (atomFormula (renderedAtom (n := n) c))) ih

theorem acceptedRender {n : ℕ} (cs : List Yasuhara.Step3.Constraint) (c : Yasuhara.Step3.Constraint) (h : Yasuhara.Step3.solve cs = some c) :
    Ps (.iff (clauseFormula (cs.map (renderedAtom (n := n))))
      (clauseFormula ((Yasuhara.Step3.renderConstraint (n := n) (some c)).map Yasuhara.Step2.NormalAtom.render))) := by
  rw [systemRender]
  have hs := solveProof (.var (0 : Fin (n+1))) cs
  rw [h] at hs
  exact iff_trans hs (iff_symm (iff_trans (swap _ _)
    (dropKnown (PsCalculus.term_reflexivity PsCalculus.PsTheory (.zero : Term (n+1))) _)))

theorem rejectedRender {n : ℕ} (cs : List Yasuhara.Step3.Constraint) (h : Yasuhara.Step3.solve cs = none) :
    Ps (.iff (clauseFormula (cs.map (renderedAtom (n := n)))) (dnfFormula [])) := by
  rw [systemRender]
  have hs := solveProof (.var (0 : Fin (n+1))) cs
  rw [h] at hs
  exact hs

end Solver
end YuTong.Presburger.PsDerivations
