module

public import PresburgerUniversalRun

/-! The full-run estimate fits strictly inside the deadline used by the
diagonal reduction. The last declaration has the original model-specific
Theorem 3 statement and takes no hardness or simulation hypothesis. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop.FullRun.Deadline

/-- The unary state-count header is part of every padded self-description. -/
theorem states_le_description (p : TapeMachine.Program) :
    p.states ≤ (description p).length := by
  simp only [description,List.length_append,Boot.index_len]
  omega

/-- For L at least eight, the simulated time allowance dominates both the
input length and the fixed constants in the interpreter bound. -/
theorem allowance (L : Nat) (large : 8≤L) :
    L≤radix (L/2) ∧ 100≤radix (L/2) := by
  let q := L/2
  have hq : 3≤q := by dsimp only [q]; omega
  have hlen : L≤2*(q+1) := by dsimp only [q]; omega
  have hs : 2*(q+1)≤(q+1)*(q+1) :=
    Nat.mul_le_mul_right (q+1) (by omega)
  have hundred : 100≤radix 3 := by decide
  exact ⟨hlen.trans (hs.trans (square_radix q)),hundred.trans (radix_mono hq)⟩

/-- Compare the audited physical time polynomial with a fourth power, including
initialization and the endpoint t = R. -/
theorem cost_lt_fourth (L n t R : Nat) (states : n≤L) (lengthFit : L≤R)
    (fast : t≤R) (large : 100≤R) :
    Boot.setupTime L n + t*cycleBudget L t < R^4 := by
  have scaled : 53*R≤R*R := Nat.mul_le_mul_right R (by omega)
  have setup : Boot.setupTime L n≤R*R := by
    unfold Boot.setupTime
    omega
  have factor : cycleBudget L t≤R*R := by
    unfold cycleBudget
    omega
  have strict : 1+R<R*R := by omega
  have positive : 0<R*R := Nat.mul_pos (by omega) (by omega)
  calc
    Boot.setupTime L n + t*cycleBudget L t ≤ R*R + R*(R*R) :=
      Nat.add_le_add setup (Nat.mul_le_mul fast factor)
    _ = (1+R)*(R*R) := by ring
    _ < (R*R)*(R*R) := mul_lt_mul_of_pos_right strict positive
    _ = R^4 := by ring

theorem before_deadline (L n t : Nat) (large : 8≤L) (states : n≤L) (fast : t≤radix (L/2)) :
    Boot.setupTime L n + t*cycleBudget L t < radix L := by
  obtain ⟨lengthFit,big⟩ := allowance L large
  calc
    _ < (radix (L/2))^4 := cost_lt_fourth L n t _ states lengthFit fast big
    _ = radix (L/2+2) := (Capacity.radix_fourth (L/2)).symm
    _ ≤ radix L := radix_mono (by omega)

/-- Use the same fixed interpreter for every simulated program, every padding
length beyond the cutoff, and either halt verdict. -/
theorem simulates_fast : SimulatesFast fromBlank := by
  intro p
  refine ⟨max 8 (description p).length,?_⟩
  intro L large b t s halt fast
  have hL : 8≤L := (Nat.le_max_left _ _).trans large
  have fit : (description p).length≤L := (Nat.le_max_right _ _).trans large
  have hn := (states_le_description p).trans fit
  let pad : TapeMachine.Word := List.replicate (L-(description p).length) .zero
  have size : (testWord p L).length=L := test_length p L fit
  obtain ⟨time,space,physical,bound,_⟩ := halts_from_blank p pad b t s halt
  change time≤Boot.setupTime (testWord p L).length p.states +
    t*cycleBudget (testWord p L).length t at bound
  rw [size] at bound
  have within : time<radix L := lt_of_le_of_lt bound (before_deadline L p.states t hL hn fast)
  have levelFit : L≤Dispatch.PackedTick.PowerRun.ClosedRun.IndexedBit.Tableau.Configuration.Transition.Complete.Reduction.level fromBlank L :=
    Nat.le_add_right L (fromBlank.states+2)
  exact ⟨time,space,physical,lt_of_lt_of_le within (radix_mono levelFit)⟩

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop.FullRun.Deadline

namespace YuTong.Presburger.Complexity

/-- Every correct tape decider has a sentence requiring more than 2^(2^(c*n))
ticks at each sufficiently large exact encoded length n, for one common c > 0. -/
theorem theorem3_tape : Theorem3Claim TapeMachine.model :=
  YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.theorem3_of_simulator _ YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct.TapeBits.Write.WorkMove.InputMove.ScanWriter.BlockWriter.TwoPass.RowWriter.DispatchWriter.HistoryWriter.LevelWriter.AddressWriter.TableauWriter.HistoryPrefixWriter.UniformHistoryWriter.ExactLengthWriter.WrittenInput.SplitTape.HeadShuttle.MarkedRead.Controller.PhysicalRun.LengthCover.HardnessTransfer.Diagonal.UniversalRowSeek.ActionReader.ActionExecute.RankReturn.UniversalDispatch.Sense.Frontier.Loop.FullRun.Deadline.simulates_fast

end YuTong.Presburger.Complexity
