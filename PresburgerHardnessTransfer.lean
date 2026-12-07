module

public import PresburgerLengthCover

/-! Exact-length transfer of an almost-everywhere source time lower bound.
The source hardness hypothesis is stated for arbitrary machines on original source words. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer

def DecidesWords (m : TapeMachine.Program) (lang : TapeMachine.Word → Prop) : Prop :=
  ∀ w, ∃ b t s, TapeMachine.Halts m w b t s ∧ (b = true ↔ lang w)

/-- Source hardness at each sufficiently large source length, for every total solver. -/
def SourceHard (source : TapeMachine.Program) (neg : Bool) : Prop :=
  ∀ m : TapeMachine.Program, DecidesWords m (fun w => Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer source w neg) →
    ∃ cutoff : Nat, ∀ L : Nat, cutoff ≤ L →
      ∃ w : TapeMachine.Word, w.length = L ∧ ∀ b t s, TapeMachine.Halts m w b t s → radix (L/2) < t

theorem solver_correct (source p : TapeMachine.Program) (neg : Bool) (r : Nat)
    (correct : TapeMachine.CorrectOnSentences p) :
    DecidesWords (combined source p neg r) (fun w => Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.sourceAnswer source w neg) := by
  intro w
  let A := sentence source neg r w
  obtain ⟨b,t,s,h⟩ := correct.1 A
  obtain ⟨u,v,run,_,_⟩ := combined_halts source p neg r w b t s h
  exact ⟨b,u,v,run,(correct.2 A b t s h).trans (Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.reduction_correct source w neg _)⟩

/-- An affine upper bound uniform in the finitely many padding residues. -/
def coefficient (p : TapeMachine.Program) := 8*stride p + 2*(historyCost p+1) + 1
def constantPart (p : TapeMachine.Program) := 8*offset p + 3*(historyCost p+1) + 5
def scale (p : TapeMachine.Program) := coefficient p + constantPart p + 8*stride p + 64

theorem affine_majorant (p : TapeMachine.Program) (r : Fin (stride p)) (L : Nat) :
    prep p r.val L ≤ scale p * (L+1) := by
  have eq := MarkedWriter.prep_affine p L
  change MarkedWriter.prepTime p L = coefficient p * L + constantPart p at eq
  rw [prep_cost,eq,Nat.mul_succ]
  have ha : coefficient p ≤ scale p := by unfold scale; omega
  have hb : constantPart p + 8*r.val ≤ scale p := by
    have hr := r.isLt
    unfold scale
    omega
  have hm := Nat.mul_le_mul_right L ha
  omega

theorem length_le_prep (p : TapeMachine.Program) (r L : Nat) :
    lengthAt p r L ≤ prep p r L := by unfold prep; omega

theorem linear_radix (q : Nat) : q+2 ≤ radix q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [radix_step]
    have h := Nat.mul_le_mul_left (radix q) (show 2 ≤ radix q by omega)
    omega

theorem square_radix (q : Nat) : (q+1)*(q+1) ≤ radix q := by
  cases q with
  | zero => decide
  | succ q => rw [radix_step]; exact Nat.mul_le_mul (linear_radix q) (linear_radix q)

theorem radix_mono {j k : Nat} (h : j ≤ k) : radix j ≤ radix k :=
  Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h)

theorem majorant_le_budget (K L : Nat) (large : 16*K ≤ L) : K*(L+1) ≤ radix (L/4) := by
  let q := L/4
  have hL : L+1 ≤ 4*(q+1) := by dsimp [q]; omega
  have hK : 4*K ≤ q+1 := by dsimp [q]; omega
  calc
    K*(L+1) ≤ K*(4*(q+1)) := Nat.mul_le_mul_left K hL
    _ = (4*K)*(q+1) := by ring
    _ ≤ (q+1)*(q+1) := Nat.mul_le_mul_right _ hK
    _ ≤ radix q := square_radix q

def simulationCost (P N T : Nat) := P + T*(4*(workBase N+(T+1))+45)

theorem quartic_bound (P N T : Nat) (hP : P≤T) (hN : N≤T) (big : 64≤T) :
    simulationCost P N T ≤ T^4 := by
  have hf : 4*(workBase N+(T+1))+45 ≤ 21*T := by unfold workBase; omega
  have hs : 22 ≤ T*T := by
    have h := Nat.mul_le_mul_right T (show 1≤T by omega)
    simp only [Nat.one_mul] at h
    omega
  have ht : T ≤ T*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T (show 1≤T by omega)
  calc
    simulationCost P N T ≤ T + T*(21*T) := Nat.add_le_add hP (Nat.mul_le_mul_left T hf)
    _ ≤ 22*(T*T) := by nlinarith only [ht]
    _ ≤ (T*T)*(T*T) := Nat.mul_le_mul_right _ hs
    _ = T^4 := by ring

theorem overhead_fits (p : TapeMachine.Program) (r : Fin (stride p)) (L : Nat)
    (large : 16*scale p ≤ L) :
    simulationCost (prep p r.val L) (lengthAt p r.val L) (radix (L/4)) ≤ radix (L/2) := by
  have hP := (affine_majorant p r L).trans (majorant_le_budget _ _ large)
  have hN := (length_le_prep p r.val L).trans hP
  have hK : 64 ≤ scale p := by unfold scale; omega
  have hL : 64 ≤ radix (L/4) := by
    have h := linear_radix (L/4)
    omega
  have hq : L/4+2 ≤ L/2 := by omega
  calc
    _ ≤ (radix (L/4))^4 := quartic_bound _ _ _ hP hN hL
    _ = radix (L/4+2) := (Capacity.radix_fourth _).symm
    _ ≤ _ := radix_mono hq

/-- A positive real constant depending only on the source machine. -/
noncomputable def rate (p : TapeMachine.Program) : ℝ := 1 / ((8*scale p : Nat) : ℝ)

theorem rate_pos (p : TapeMachine.Program) : 0 < rate p := by
  have h : 0 < 8*scale p := by unfold scale; omega
  unfold rate
  exact div_pos (by norm_num) (by exact_mod_cast h)

theorem real_target (p : TapeMachine.Program) (r : Fin (stride p)) (L : Nat)
    (large : 16*scale p ≤ L) :
    doubleExp (rate p) (lengthAt p r.val L) ≤ (radix (L/4) : ℝ) := by
  let q := L/4
  have hK : 64 ≤ scale p := by unfold scale; omega
  have hL : L+1 ≤ 8*q := by dsimp [q]; omega
  have hN : lengthAt p r.val L ≤ q*(8*scale p) := calc
    _ ≤ scale p * (L+1) := (length_le_prep _ _ _).trans (affine_majorant p r L)
    _ ≤ scale p * (8*q) := Nat.mul_le_mul_left _ hL
    _ = _ := by ring
  have hD : (0:ℝ) < ((8*scale p : Nat) : ℝ) := by exact_mod_cast (show 0 < 8*scale p by omega)
  have hNR : (lengthAt p r.val L : ℝ) ≤ (q : ℝ) * ((8*scale p : Nat) : ℝ) := by exact_mod_cast hN
  have hx : rate p * (lengthAt p r.val L : ℝ) ≤ (q : ℝ) := by
    unfold rate
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hD).mpr hNR
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have eq1 : Real.rpow 2 (q:ℝ) = ((2^q : Nat):ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact Real.rpow_natCast (2 : ℝ) q
  calc
    _ ≤ Real.rpow 2 (Real.rpow 2 (q:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h2 (Real.rpow_le_rpow_of_exponent_le h2 hx)
    _ = Real.rpow 2 ((2^q : Nat):ℝ) := congrArg (Real.rpow 2) eq1
    _ = (radix q : ℝ) := (Real.rpow_natCast (2:ℝ) (2^q : Nat)).trans (by simp [radix])

/-- The witness is the actual padded sentence obtained from the selected source word. -/
theorem hard_sentence (source p : TapeMachine.Program) (neg : Bool) (r : Fin (stride source))
    (w : TapeMachine.Word) (large : 16*scale source ≤ w.length)
    (hard : ∀ b t s, TapeMachine.Halts (combined source p neg r.val) w b t s → radix (w.length/2) < t) :
    ∀ b t s, TapeMachine.Halts p (Encoding.encodeFormula (sentence source neg r.val w)) b t s →
      doubleExp (rate source) (lengthAt source r.val w.length) < (t:ℝ) := by
  intro b t s h
  let N := lengthAt source r.val w.length
  let T := radix (w.length/4)
  have ht : T < t := by
    by_contra hn
    have fast : t ≤ T := by omega
    obtain ⟨u,v,run,hu,_⟩ := combined_halts source p neg r.val w b t s h
    have space := (TapeMachine.after_within p (encodedWord source neg r.val w) t).2.2
    have clockEq : (TapeMachine.after p (encodedWord source neg r.val w) t).clock = t := h.2.1
    have peakEq : (TapeMachine.after p (encodedWord source neg r.val w) t).peak = s := h.2.2
    have hs : s≤T+1 := by
      rw [peakEq,clockEq] at space
      omega
    have size := word_length source neg r.val w
    change (encodedWord source neg r.val w).length = N at size
    change u ≤ prep source r.val w.length+t*(4*(workBase (encodedWord source neg r.val w).length+s)+45) at hu
    rw [size] at hu
    have factor : 4*(workBase N+s)+45 ≤ 4*(workBase N+(T+1))+45 := by omega
    have hu' : u ≤ simulationCost (prep source r.val w.length) N T :=
      hu.trans (Nat.add_le_add_left (Nat.mul_le_mul fast factor) _)
    exact (Nat.not_lt_of_ge (hu'.trans (overhead_fits source r w.length large))) (hard b u v run)
  exact lt_of_le_of_lt (real_target source r w.length large) (by exact_mod_cast ht)

/-- A single hard source language suffices for the essay's exact Theorem 3 quantifiers. -/
theorem theorem3_of_sourceHard (source : TapeMachine.Program) (neg : Bool)
    (hard : SourceHard source neg) : Theorem3Claim TapeMachine.model := by
  classical
  apply TapeMachine.lower_statement_iff.mpr
  refine ⟨rate source, rate_pos source, ?_⟩
  intro p correct
  have family (r : Fin (stride source)) := hard (combined source p neg r.val) (solver_correct source p neg r.val correct)
  choose cut witness using family
  let K := max (16*scale source) (Finset.univ.sup cut)
  refine ⟨stride source*K + offset source, ?_⟩
  intro N big
  have large : offset source ≤ N := by omega
  obtain ⟨r,hr⟩ := cover source N large
  let L := (N-offset source)/stride source
  have hKL : K ≤ L := by
    by_contra hn
    have h : L+1 ≤ K := by omega
    have hmul := Nat.mul_le_mul_left (stride source) h
    change stride source*L+(offset source+r.val)=N at hr
    rw [Nat.mul_succ] at hmul
    have rem := r.isLt
    omega
  have hcut : cut r ≤ Finset.univ.sup cut := Finset.le_sup (Finset.mem_univ r)
  have hc : cut r ≤ L := hcut.trans
    ((Nat.le_max_right (16*scale source) (Finset.univ.sup cut)).trans hKL)
  have hL : 16*scale source ≤ L := (Nat.le_max_left _ _).trans hKL
  obtain ⟨w,hw,slow⟩ := witness r L hc
  have size : lengthAt source r.val w.length = N := (congrArg (lengthAt source r.val) hw).trans hr
  refine ⟨sentence source neg r.val w, (word_length source neg r.val w).trans size, ?_⟩
  intro b t s h
  rw [←size]
  exact hard_sentence source p neg r w (by simpa only [hw] using hL)
    (by simpa only [hw] using slow) b t s h

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer
