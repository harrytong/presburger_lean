import YasuharaIteration

open YuTong.Presburger
open YuTong.Presburger.Yasuhara

namespace EvenDemo

-- ∃ x : ℕ, x + x = y。进入绑定子后，0 指 x，1 指自由变量 y。
def demoInput : Formula 1 := .ex (.atom (.eq (.add (.var 0) (.var 0)) (.var 1)))
def result : QF 1 := Iteration.eliminate demoInput

-- 对任意 y，生成的公式恰好判定偶数。
theorem result_iff_even (y : ℕ) : result.eval (fun _ => y) ↔ 2 ∣ y := by
  apply (Iteration.eliminate_correct demoInput (fun _ => y)).trans
  change (∃ x : ℕ, x + x = y) ↔ 2 ∣ y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by omega⟩

-- 下面的三个函数只负责显示消去后的语法树。
private def showTerm : Term 1 → String
  | .zero => "0"
  | .var _ => "y"
  | .succ t => "(" ++ showTerm t ++ " + 1)"
  | .add s t => "(" ++ showTerm s ++ " + " ++ showTerm t ++ ")"

private def showAtom : Atom 1 → String
  | .eq s t => showTerm s ++ " = " ++ showTerm t
  | .lt s t => showTerm s ++ " < " ++ showTerm t
  | .cong k _ s t => showTerm s ++ " ≡ " ++ showTerm t ++ " (mod " ++ toString k ++ ")"

private def showFormula : QF 1 → String
  | .top => "⊤"
  | .bot => "⊥"
  | .atom a => showAtom a
  | .neg p => "¬(" ++ showFormula p ++ ")"
  | .conj p q => "(" ++ showFormula p ++ " ∧ " ++ showFormula q ++ ")"
  | .disj p q => "(" ++ showFormula p ++ " ∨ " ++ showFormula q ++ ")"

#eval showFormula result
#eval (Iteration.render demoInput).quantifierCount
#eval (List.range 6).map (fun y => result.check (fun _ => y))

end EvenDemo
