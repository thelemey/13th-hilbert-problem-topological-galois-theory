import Septic.ThresholdAverage
import Septic.ThresholdScore
import Septic.ThresholdFanoSize
import Septic.PolynomialCriterion

/-! Записка 53. Общая верхняя граница взвешенной суммы на любом конечном множестве мест. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]
    (π : A7 ≃* Aut D) (h : CurveField k M)

open Fano

include h in
omit [IsGalois D M] in
theorem upper (hg : 2 ≤ gapGenus k M) (U : Finset (Place k M)) :
    (∑ w ∈ U, weight (localGroup π w)) ≤ 380*(2*(gapGenus k M:ℤ)-2)+262080 := by
  letI : IsPretransitive A7 Label := ⟨moveLabel⟩
  have ha := average Label π h U
  rw [stab_total,order_A7,Nat.card_fin] at ha
  have hb := average Planes π h U
  have hs := stab_sub Planes A7
  rw [perm_card] at hs
  have hm := mul_le_mul_of_nonneg_right
    (show (Nat.card Planes : ℤ) ≤ 30 by exact_mod_cast Fano.size)
    (show 0 ≤ 2*(gapGenus k M:ℤ)-2 by omega)
  simp_rw [weight_eq]
  rw [sum_add_distrib,← mul_sum]
  omega

end Septic.Threshold
