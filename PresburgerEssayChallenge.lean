import Presburger
import YasuharaTruthComputability
import PresburgerMachineModel

/-! Comparator's reference for the four numbered essay theorems.
The four proof holes belong to the reference statements only.
Build this module separately from PresburgerEssayTheorems. -/
set_option autoImplicit false

namespace YuTong.Presburger.Essay

theorem theorem1 (e : Elementary 0) :
    e.check emptyEnv = true ↔ e.eval emptyEnv := by
  sorry

theorem theorem2 :
    ∃ check : ℕ → Bool, Primrec check ∧
      ∀ k, check k = true ↔ ComputabilityFoundation.YasuharaTruth.TrueSentenceCode k := by
  sorry

theorem theorem3 : Complexity.Theorem3Claim Complexity.TapeMachine.model := by
  sorry

theorem theorem4 : Complexity.Theorem4Claim Complexity.TapeMachine.model := by
  sorry

end YuTong.Presburger.Essay
