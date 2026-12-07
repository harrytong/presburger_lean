module

public import YasuharaUniformTraversal

/-!
Primitive-recursive iteration of the original Yasuhara advance operation.
Fuel, scope, and changing numeric states are inputs to one finite iterator.
Original token length plus one bounds the number of advance calls, not the
size of intermediate formulas. The final QF is exactly Iteration.eliminate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformFinish

abbrev State := Option YasuharaUniformBranches.ResultCode

/-- Completed states are absorbing; pending states call the verified advance. -/
def resume (n : ℕ) : YasuharaUniformBranches.ResultCode → State :=
  Sum.elim (fun q => some (.inl q)) (YasuharaUniformTraversal.advanceTokens n)

def tick (n : ℕ) (s : State) : State := s.bind (resume n)

def loop (fuel n : ℕ) (s : State) : State :=
  Nat.rec (motive := fun _ => State) s (fun _ previous => tick n previous) fuel

def final (s : State) : Option TermTokens :=
  s.bind (Sum.elim some (fun _ => none))

theorem resume_primrec : Primrec₂ resume := by
  have hd : Primrec₂ (fun (_n : ℕ) (q : TermTokens) =>
      some (Sum.inl q : YasuharaUniformBranches.ResultCode)) :=
    Primrec.option_some.comp (sumLeft_primrec.comp Primrec.snd)
  exact YasuharaStep3Computability.sumDispatch_primrec _ _ hd
    YasuharaUniformTraversal.advanceTokens_primrec

theorem tick_primrec : Primrec₂ tick :=
  Primrec.option_bind Primrec.snd
    (resume_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem loop_primrec : Primrec₂ (fun (p : ℕ × State) fuel => loop fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × State) (r : ℕ × State) => tick p.1 r.2) :=
    tick_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.snd hs

theorem final_primrec : Primrec final := by
  have hf : Primrec (Sum.elim (some : TermTokens → Option TermTokens) (fun _ : TermTokens => none)) :=
    YasuharaIterationBranches.sumElim_primrec _ _ Primrec.option_some (Primrec.const none)
  exact Primrec.option_bind Primrec.id (hf.comp Primrec.snd)

theorem tick_none (n : ℕ) : tick n none = none := rfl

theorem tick_done (n : ℕ) (q : TermTokens) : tick n (some (.inl q)) = some (.inl q) := rfl

theorem tick_encode {n : ℕ} (f : Formula n) :
    tick n (some (.inr (CoreTranslation.encodeCore f))) =
      some (YasuharaUniformBranches.resultCode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) :=
  YasuharaUniformTraversal.advanceTokens_encode f

theorem loop_zero (n : ℕ) (s : State) : loop 0 n s = s := rfl

theorem loop_succ (fuel n : ℕ) (s : State) : loop (fuel+1) n s = tick n (loop fuel n s) := rfl

/-- Moving the first step outside the iterator makes the descent proof explicit. -/
theorem loop_succ_start (fuel n : ℕ) (s : State) :
    loop (fuel+1) n s = loop fuel n (tick n s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change tick n (loop (fuel+1) n s) = tick n (loop fuel n (tick n s))
    rw [ih]

theorem loop_none (fuel n : ℕ) : loop fuel n none = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change tick n (loop fuel n none) = none
    rw [ih]
    rfl

theorem loop_done (fuel n : ℕ) (q : TermTokens) : loop fuel n (some (.inl q)) = some (.inl q) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change tick n (loop fuel n (some (.inl q))) = some (.inl q)
    rw [ih]
    rfl

/-- Expose the original well-founded equation once, without recursively unfolding it. -/
theorem eliminate_unfold {n : ℕ} (f : Formula n) :
    Yasuhara.Iteration.eliminate f =
      match Yasuhara.Iteration.advance f with
      | .done q _ _ => q
      | .reduced g _ _ => Yasuhara.Iteration.eliminate g := by
  unfold Yasuhara.Iteration.eliminate
  rw [Yasuhara.Iteration.finish]
  cases Yasuhara.Iteration.advance f <;> rfl

theorem eliminate_done {n : ℕ} (f : Formula n) (q : QF n)
    (hc : ∀ ρ, q.eval ρ ↔ f.eval ρ) (hz : f.quantifierCount = 0)
    (h : Yasuhara.Iteration.advance f = .done q hc hz) :
    Yasuhara.Iteration.eliminate f = q := by
  have he := eliminate_unfold f
  simpa only [h] using he

theorem eliminate_reduced {n : ℕ} (f g : Formula n)
    (hc : Formula.Equiv g f) (hd : g.quantifierCount+1 = f.quantifierCount)
    (h : Yasuhara.Iteration.advance f = .reduced g hc hd) :
    Yasuhara.Iteration.eliminate f = Yasuhara.Iteration.eliminate g := by
  have he := eliminate_unfold f
  simpa only [h] using he

/-- One extra call recognizes the completed QF after the last binder reduction. -/
theorem loop_sufficient (fuel : ℕ) {n : ℕ} (f : Formula n)
    (hf : f.quantifierCount < fuel) :
    loop fuel n (some (.inr (CoreTranslation.encodeCore f))) =
      some (.inl (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f))) := by
  induction fuel generalizing n f with
  | zero => omega
  | succ fuel ih =>
    rw [loop_succ_start,tick_encode]
    cases ha : Yasuhara.Iteration.advance f with
    | done q hc hz =>
      change loop fuel n (some (.inl (YasuharaUniformBranches.qfCode q))) = _
      rw [loop_done,eliminate_done f q hc hz ha]
    | reduced g hc hd =>
      change loop fuel n (some (.inr (CoreTranslation.encodeCore g))) = _
      have hg : g.quantifierCount < fuel := by omega
      simpa only [eliminate_reduced f g hc hd ha] using ih g hg

/-- A completed result is exact even when the caller supplied its own fuel. -/
theorem loop_success (fuel : ℕ) {n : ℕ} (f : Formula n) (out : TermTokens)
    (h : loop fuel n (some (.inr (CoreTranslation.encodeCore f))) = some (.inl out)) :
    YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f) = out := by
  induction fuel generalizing n f with
  | zero => cases h
  | succ fuel ih =>
    rw [loop_succ_start,tick_encode] at h
    cases ha : Yasuhara.Iteration.advance f with
    | done q hc hz =>
      simp only [ha,YasuharaIterationBranches.erase,YasuharaUniformBranches.resultCode] at h
      change loop fuel n (some (.inl (YasuharaUniformBranches.qfCode q))) = some (.inl out) at h
      rw [loop_done] at h
      rw [eliminate_done f q hc hz ha]
      exact Sum.inl.inj (Option.some.inj h)
    | reduced g hc hd =>
      simp only [ha,YasuharaIterationBranches.erase,YasuharaUniformBranches.resultCode] at h
      change loop fuel n (some (.inr (CoreTranslation.encodeCore g))) = some (.inl out) at h
      rw [eliminate_reduced f g hc hd ha]
      exact ih g h

theorem quantifiers_le_size {n : ℕ} (f : Formula n) :
    f.quantifierCount ≤ CoreTranslation.coreSize f := by
  induction f <;> simp only [Formula.quantifierCount,CoreTranslation.coreSize] at * <;> omega

theorem quantifiers_le_tokens {n : ℕ} (f : Formula n) :
    f.quantifierCount ≤ (CoreTranslation.encodeCore f).length :=
  (quantifiers_le_size f).trans (CoreTranslation.coreSize_le_length f)

/-- Input validation applies even for zero fuel. Only completed states are returned. -/
def run (fuel n : ℕ) (xs : TermTokens) : Option TermTokens :=
  (YasuharaUniformBranches.validateFormula n xs).bind
    (fun _ => final (loop fuel n (some (.inr xs))))

theorem run_primrec : Primrec (fun p : ℕ × ℕ × TermTokens => run p.1 p.2.1 p.2.2) := by
  have hi : Primrec (fun p : ℕ × ℕ × TermTokens =>
      (p.2.1,some (Sum.inr p.2.2 : YasuharaUniformBranches.ResultCode))) :=
    (Primrec.fst.comp Primrec.snd).pair
      (Primrec.option_some.comp (sumRight_primrec.comp (Primrec.snd.comp Primrec.snd)))
  have ho : Primrec (fun p : ℕ × ℕ × TermTokens => final (loop p.1 p.2.1 (some (.inr p.2.2)))) :=
    final_primrec.comp (loop_primrec.comp hi Primrec.fst)
  exact Primrec.option_bind
    (YasuharaUniformBranches.validateFormula_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (ho.comp Primrec.fst)

theorem run_encode (fuel : ℕ) {n : ℕ} (f : Formula n) :
    run fuel n (CoreTranslation.encodeCore f) = final (loop fuel n (some (.inr (CoreTranslation.encodeCore f)))) := by
  unfold run
  rw [YasuharaUniformBranches.validateFormula_restore,CoreTranslation.decodeCore_encode]
  rfl

theorem run_sufficient (fuel : ℕ) {n : ℕ} (f : Formula n) (hf : f.quantifierCount < fuel) :
    run fuel n (CoreTranslation.encodeCore f) = some (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f)) := by
  rw [run_encode,loop_sufficient fuel f hf]
  rfl

theorem final_some (s : State) (out : TermTokens) (h : final s = some out) : s = some (.inl out) := by
  cases s with
  | none => cases h
  | some r =>
    cases r with
    | inl q =>
      have he : q = out := Option.some.inj h
      subst out
      rfl
    | inr f => cases h

theorem run_sound (fuel n : ℕ) (xs out : TermTokens) (h : run fuel n xs = some out) :
    ∃ f : Formula n, CoreTranslation.encodeCore f = xs ∧
      YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f) = out := by
  unfold run at h
  rw [YasuharaUniformBranches.validateFormula_restore] at h
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [hd] at h
  | some f =>
    have he := CoreTranslation.decodeCore_sound n xs f hd
    refine ⟨f,he,?_⟩
    rw [hd] at h
    change final (loop fuel n (some (.inr xs))) = some out at h
    have hr := h
    rw [← he] at hr
    exact loop_success fuel f out (final_some _ out hr)

/-- The original stream supplies the iteration bound. Each advance derives its own traversal fuel. -/
def finishTokens (n : ℕ) (xs : TermTokens) : Option TermTokens := run (xs.length+1) n xs

theorem finishTokens_primrec : Primrec₂ finishTokens :=
  run_primrec.comp ((Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)).pair (Primrec.fst.pair Primrec.snd))

theorem finishTokens_encode {n : ℕ} (f : Formula n) :
    finishTokens n (CoreTranslation.encodeCore f) = some (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f)) :=
  run_sufficient _ f (by have h := quantifiers_le_tokens f; omega)

theorem finishTokens_spec (n : ℕ) (xs : TermTokens) :
    finishTokens n xs = (CoreTranslation.decodeCore n xs).map
      (fun f => YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f)) := by
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [finishTokens,run,YasuharaUniformBranches.validateFormula_restore,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n xs f hd
    subst xs
    change finishTokens n (CoreTranslation.encodeCore f) = some (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f))
    exact finishTokens_encode f

/-- Scope and original Formula code are the two arguments of a single PR wrapper. -/
def finishNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.canonicalTokens code).bind
    (fun xs => (finishTokens n xs).map pack)

theorem finishNumber_primrec : Primrec₂ finishNumber :=
  Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)
    ((Primrec.option_map₁ pack_primrec).comp
      (finishTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem finishNumber_computable : Computable₂ finishNumber := finishNumber_primrec.to_comp

theorem finishNumber_encode {n : ℕ} (f : Formula n) :
    finishNumber n (Encodable.encode f) = some (Encodable.encode (Yasuhara.Iteration.eliminate f)) := by
  rw [CoreTranslation.core_encode_eq]
  unfold finishNumber
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  change (finishTokens n (CoreTranslation.encodeCore f)).map pack = _
  rw [finishTokens_encode]
  rfl

theorem finishNumber_decode {n : ℕ} (f : Formula n) :
    (finishNumber n (Encodable.encode f)).bind (Encodable.decode (α := QF n)) =
      some (Yasuhara.Iteration.eliminate f) := by
  rw [finishNumber_encode]
  exact Encodable.encodek _

theorem finishNumber_decode_formula {n : ℕ} (f : Formula n) :
    (finishNumber n (Encodable.encode f)).bind (Encodable.decode (α := Formula n)) =
      some (Yasuhara.Iteration.render f) := by
  rw [finishNumber_encode]
  have he : Encodable.encode (Yasuhara.Iteration.eliminate f) = Encodable.encode (Yasuhara.Iteration.render f) := by
    rw [Yasuhara.Iteration.render,YasuharaIterationBranches.embedQF_eq]
    rfl
  rw [he]
  exact Encodable.encodek _

theorem finishNumber_sound (n code out : ℕ) (h : finishNumber n code = some out) :
    ∃ f : Formula n, Encodable.encode f = code ∧ out = Encodable.encode (Yasuhara.Iteration.eliminate f) := by
  unfold finishNumber at h
  cases hx : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [hx] at h
  | some xs =>
    simp only [hx,Option.bind_some] at h
    change (finishTokens n xs).map pack = some out at h
    rw [finishTokens_spec] at h
    cases hd : CoreTranslation.decodeCore n xs with
    | none => simp [hd] at h
    | some f =>
      have hf : Encodable.encode f = code := by
        rw [CoreTranslation.core_encode_eq,CoreTranslation.decodeCore_sound n xs f hd]
        exact YasuharaUniformNormalization.canonicalTokens_sound code xs hx
      refine ⟨f,hf,?_⟩
      rw [hd] at h
      change some (pack (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f))) = some out at h
      exact (Option.some.inj h).symm

theorem finishNumber_reject (n code : ℕ) (h : Encodable.decode (α := Formula n) code = none) :
    finishNumber n code = none := by
  cases hs : finishNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨f,hf,_⟩ := finishNumber_sound n code out hs
    rw [← hf,Encodable.encodek] at h
    cases h

theorem finishNumber_exists_iff (n code : ℕ) :
    (∃ out, finishNumber n code = some out) ↔ ∃ f : Formula n, Encodable.encode f = code := by
  constructor
  · rintro ⟨out,ho⟩
    obtain ⟨f,hf,_⟩ := finishNumber_sound n code out ho
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,finishNumber_encode f⟩

theorem finishNumber_semantics (n code out : ℕ) (h : finishNumber n code = some out) :
    ∃ f : Formula n, ∃ q : QF n, Encodable.encode f = code ∧ Encodable.decode out = some q ∧
      (∀ ρ, q.eval ρ ↔ f.eval ρ) := by
  obtain ⟨f,hf,ho⟩ := finishNumber_sound n code out h
  refine ⟨f,Yasuhara.Iteration.eliminate f,hf,?_,Yasuhara.Iteration.eliminate_correct f⟩
  rw [ho]
  exact Encodable.encodek _

/-- Fixed-scope typed classification follows from the uniform numeric result. -/
def recoverQF (n : ℕ) (o : Option ℕ) : QF n :=
  Option.getD (o.bind (Encodable.decode (α := QF n))) .top

theorem recoverQF_primrec (n : ℕ) : Primrec (recoverQF n) := by
  have hd : Primrec (fun o : Option ℕ => o.bind (Encodable.decode (α := QF n))) :=
    Primrec.option_bind Primrec.id (Primrec.decode.comp Primrec.snd)
  have hs : Primrec₂ (fun (_o : Option ℕ) (q : QF n) => q) := Primrec.snd
  have h := Primrec.option_casesOn hd (Primrec.const (QF.top : QF n)) hs
  exact Primrec.of_eq h (fun o => by
    unfold recoverQF
    cases o.bind (Encodable.decode (α := QF n)) <;> rfl)

theorem recoverQF_finish {n : ℕ} (f : Formula n) :
    recoverQF n (finishNumber n (Encodable.encode f)) = Yasuhara.Iteration.eliminate f := by
  unfold recoverQF
  rw [finishNumber_decode]
  rfl

theorem eliminate_primrec (n : ℕ) : Primrec (Yasuhara.Iteration.eliminate (n := n)) := by
  have h : Primrec (fun f : Formula n => recoverQF n (finishNumber n (Encodable.encode f))) :=
    (recoverQF_primrec n).comp (finishNumber_primrec.comp (Primrec.const n) Primrec.encode)
  exact Primrec.of_eq h (fun f => recoverQF_finish f)

theorem eliminate_computable (n : ℕ) : Computable (Yasuhara.Iteration.eliminate (n := n)) :=
  (eliminate_primrec n).to_comp

/-- Full positive DNF iteration is an exact composition with the existing Step 1. -/
def positiveNumber (n code : ℕ) : Option ℕ :=
  (finishNumber n code).bind (YasuharaUniformNormalization.step1Number n)

theorem positiveNumber_primrec : Primrec₂ positiveNumber :=
  Primrec.option_bind finishNumber_primrec
    (YasuharaUniformNormalization.step1Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem positiveNumber_encode {n : ℕ} (f : Formula n) :
    positiveNumber n (Encodable.encode f) = some (YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF f)) := by
  unfold positiveNumber
  rw [finishNumber_encode]
  exact YasuharaUniformNormalization.step1Number_encode (Yasuhara.Iteration.eliminate f)

theorem positiveNumber_sound (n code out : ℕ) (h : positiveNumber n code = some out) :
    ∃ f : Formula n, Encodable.encode f = code ∧
      out = YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF f) := by
  cases hh : finishNumber n code with
  | none => simp [positiveNumber,hh] at h
  | some qcode =>
    obtain ⟨f,hf,_⟩ := finishNumber_sound n code qcode hh
    refine ⟨f,hf,?_⟩
    have he : positiveNumber n code = some (YasuharaLiterals.packDNF (Yasuhara.Iteration.positiveDNF f)) := by
      rw [← hf]
      exact positiveNumber_encode f
    exact (Option.some.inj (he.symm.trans h)).symm

theorem positiveNumber_reject (n code : ℕ) (h : Encodable.decode (α := Formula n) code = none) :
    positiveNumber n code = none := by
  unfold positiveNumber
  rw [finishNumber_reject n code h]
  rfl

theorem positiveDNF_primrec (n : ℕ) : Primrec (Yasuhara.Iteration.positiveDNF (n := n)) :=
  (YasuharaNormalization.step1_primrec n).comp (eliminate_primrec n)

/-- The original quantifier-free Formula rendering is classified too. -/
theorem render_primrec (n : ℕ) : Primrec (Yasuhara.Iteration.render (n := n)) :=
  (YasuharaIterationBranches.embedQF_primrec n).comp (eliminate_primrec n)

theorem finish_render_quantifiers {n : ℕ} (f : Formula n) :
    (Yasuhara.Iteration.render f).quantifierCount = 0 := Yasuhara.Iteration.render_quantifiers f

theorem run_zero (n : ℕ) (xs : TermTokens) : run 0 n xs = none := by
  unfold run
  cases YasuharaUniformBranches.validateFormula n xs <;> rfl

theorem exact_count_budget {n : ℕ} (f : Formula n) :
    run (f.quantifierCount+1) n (CoreTranslation.encodeCore f) =
      some (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f)) :=
  run_sufficient _ f (by omega)

theorem zero_quantifier_one_scan {n : ℕ} (f : Formula n) (h : f.quantifierCount = 0) :
    run 1 n (CoreTranslation.encodeCore f) =
      some (YasuharaUniformBranches.qfCode (Yasuhara.Iteration.eliminate f)) :=
  run_sufficient _ f (by omega)

theorem pending_zero (n : ℕ) (xs : TermTokens) :
    final (loop 0 n (some (.inr xs))) = none := rfl

theorem done_zero (n : ℕ) (xs : TermTokens) :
    final (loop 0 n (some (.inl xs))) = some xs := rfl

theorem done_stays_done (fuel n : ℕ) (xs : TermTokens) :
    final (loop fuel n (some (.inl xs))) = some xs := by
  rw [loop_done]
  rfl

theorem failure_stays_failure (fuel n : ℕ) : final (loop fuel n none) = none := by
  rw [loop_none]
  rfl

theorem empty_tokens_rejected (n : ℕ) : finishTokens n [] = none := by
  rw [finishTokens_spec]
  rfl

theorem scope_zero_finish (f : Formula 0) :
    (finishNumber 0 (Encodable.encode f)).bind (Encodable.decode (α := QF 0)) =
      some (Yasuhara.Iteration.eliminate f) := finishNumber_decode f

theorem alternating_binders (p : Formula 2) :
    (finishNumber 0 (Encodable.encode (Formula.all (Formula.ex p)))).bind
      (Encodable.decode (α := QF 0)) =
      some (Yasuhara.Iteration.eliminate (Formula.all (Formula.ex p))) :=
  finishNumber_decode _

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformFinish
