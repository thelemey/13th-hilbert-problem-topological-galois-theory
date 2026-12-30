import Septic.QuarticMotionCycleCoefficient
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Записка 62. §6. Точная взвешенная сумма квадратов коэффициентов. -/
namespace Septic.QuarticMotion
open Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem third_norm :
    (cycleRows.map (fun m => ((thirdValue m : ℚ)^2 / (centralWeight m : ℚ)))).sum = 1 := by
  decide +kernel

theorem cycle_norm (Q : CycleRow → ℤ[X])
    (hQ : ∀ m, totalSize m = 7 → cycleProduct m = (1+X)*Q m) :
    (cycleRows.map (fun m => (((Q m).coeff 3 : ℚ)^2 / (centralWeight m : ℚ)))).sum = 1 := by
  have hn : (1+X : ℤ[X]) ≠ 0 := by
    intro he
    have hu := congrArg (eval (0 : ℤ)) he
    simp at hu
  rw [← third_norm]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hs := (cycle_rows_iff m).mp hm
  obtain ⟨P,hp,hh⟩ := third_coefficient m hs
  have he : Q m = P := mul_left_cancel₀ hn ((hQ m hs).symm.trans hp)
  rw [he,hh]

end Septic.QuarticMotion
