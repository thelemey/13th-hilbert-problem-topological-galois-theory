import Septic.HasseRatioShift

/-! Записка 55. §6. Вычисление частных производных по правилу частного в поле рациональных функций. Точное сравнение двух определителей. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {R K Ω : Type} [CommRing R] [Field K] [Field Ω] {U Z : Ratio3 R}
    {g : R →+* K} {r s : K} {j : Polynomial K →+* Ω} (hj : Function.Injective j)

namespace Ratio3

noncomputable def partialAt (U : Ratio3 R) (g : R →+* K) (j : Polynomial K →+* Ω)
    (i : Fin 3) : Ω :=
  (j (onCurve g (pderiv i U.num)) * j (onCurve g U.den) -
    j (onCurve g U.num) * j (onCurve g (pderiv i U.den))) / j (onCurve g U.den)^2

include hj

theorem Constant.partialAt_mul (hu : U.Constant g r) (i : Fin 3) :
    U.partialAt g j i * j (onCurve g U.den) = j (U.slope g r i) := by
  have hn := (map_ne_zero_iff j hj).mpr hu.2
  rw [partialAt,hu.1,map_mul,slope,map_sub,map_mul,sq,div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero hn hn)).mpr
  ring

theorem jacobian_iff (hu : U.Constant g r) (hz : Z.Constant g s) :
    U.Nondegenerate Z g r s ↔
      U.partialAt g j 1 * Z.partialAt g j 2 - U.partialAt g j 2 * Z.partialAt g j 1 ≠ 0 := by
  have h := mul_ne_zero ((map_ne_zero_iff j hj).mpr hu.2) ((map_ne_zero_iff j hj).mpr hz.2)
  unfold Nondegenerate
  rw [← map_ne_zero_iff j hj,map_sub,map_mul,map_mul,
    ← hu.partialAt_mul hj,← hu.partialAt_mul hj,← hz.partialAt_mul hj,← hz.partialAt_mul hj]
  rw [mul_mul_mul_comm (U.partialAt g j 1),mul_mul_mul_comm (U.partialAt g j 2),← sub_mul]
  exact ⟨fun h' h0 => h' (by rw [h0,zero_mul]),fun h' => mul_ne_zero h' h⟩

end Ratio3

end Septic.HasseWitt
