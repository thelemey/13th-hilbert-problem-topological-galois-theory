import Septic.ValueAlgebra

/-! Записка 49, §7. Специализация наклона и координат суммы на произвольной модели Вейерштрасса. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
open Filter
variable {W : WeierstrassCurve F} {r z m : M} {c d s : F}

namespace Value

theorem negY (W : WeierstrassCurve F) (hx : Value w x a) (hy : Value w y b) :
    Value w ((W.baseChange M).toAffine.negY x y) (W.toAffine.negY a b) :=
  (hy.neg.sub ((const w W.a₁).mul hx)).sub (const w W.a₃)

theorem addX (W : WeierstrassCurve F) (hx : Value w x a) (hr : Value w r c)
    (hm : Value w m s) : Value w ((W.baseChange M).toAffine.addX x r m) (W.toAffine.addX a c s) :=
  ((((hm.pow 2).add ((const w W.a₁).mul hm)).sub (const w W.a₂)).sub hx).sub hr

theorem addY (W : WeierstrassCurve F) (hx : Value w x a) (hr : Value w r c)
    (hy : Value w y b) (hm : Value w m s) :
    Value w ((W.baseChange M).toAffine.addY x r y m) (W.toAffine.addY a c b s) :=
  negY W (addX W hx hr hm) ((hm.mul ((addX W hx hr hm).sub hx)).add hy)

theorem slope (W : WeierstrassCurve F) (hx : Value w x a) (hr : Value w r c)
    (hy : Value w y b) (hz : Value w z d) (he : a = c ↔ x = r)
    (hb : a = c → b ≠ W.toAffine.negY a b)
    (hd : a = c → b ≠ W.toAffine.negY c d) (hg : x = r → y ≠ (W.baseChange M).toAffine.negY r z) :
    Value w ((W.baseChange M).toAffine.slope x r y z) (W.toAffine.slope a c b d) := by
  by_cases hu : a = c
  · have hu' := he.mp hu
    rw [slope_of_Y_ne hu' (hg hu'),slope_of_Y_ne hu (hd hu)]
    have h₃ : Value w (3:M) (3:F) := by simpa using number w 3
    have h₂ : Value w (2:M) (2:F) := by simpa using number w 2
    exact ((((h₃.mul (hx.pow 2)).add ((h₂.mul (const w W.a₂)).mul hx)).add
      (const w W.a₄)).sub ((const w W.a₁).mul hy)).div
      (hy.sub (negY W hx hy)) (sub_ne_zero.mpr (hb hu))
  rw [slope_of_X_ne (mt he.mpr hu),slope_of_X_ne hu]
  exact (hy.sub hz).div (hx.sub hr) (sub_ne_zero.mpr hu)

end Value

end Septic.Pic
