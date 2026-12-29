import Septic.HasseDetTwo
import Septic.HasseDetFour
import Septic.HasseModes
import Septic.HasseLists
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Записка 55. §5, (6). Оба определителя и оба следа на полном множестве индексов. -/
namespace Septic.HasseWitt
variable (k : Type) [Field k] [CharP k 17]

theorem determinants (four : Bool) : (HW k four).det = 13 := by
  cases four
  · exact (hw_values k Table2.valid Table2.ordered rfl).1.trans (Table2.determinant k)
  · exact (hw_values k Table4.valid Table4.ordered rfl).1.trans (Table4.determinant k)

theorem traces (four : Bool) : (HW k four).trace = if four then 8 else 4 := by
  cases four
  · exact (hw_values k Table2.valid Table2.ordered rfl).2.trans (Table2.trace k)
  · exact (hw_values k Table4.valid Table4.ordered rfl).2.trans (Table4.trace k)

theorem invertible (four : Bool) : IsUnit (HW k four) := by
  rw [Matrix.isUnit_iff_isUnit_det,determinants,isUnit_iff_ne_zero]
  change (↑(13:ℕ) : k) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff k 17]
  decide

theorem left_injective (four : Bool) : Function.Injective (HW k four).vecMul :=
  Matrix.vecMul_injective_iff_isUnit.mpr (invertible k four)

end Septic.HasseWitt
