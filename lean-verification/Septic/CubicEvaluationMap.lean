import Septic.CubicReduction
import Septic.CubicBounds

/-! Записка 49, §6. Вычисление функций координатного кольца
в конечной точке кубики и описание ядра. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
noncomputable section
variable {M : Type} [Field M] {W : WeierstrassCurve M} {x y : M}

def value (h : W.toAffine.Nonsingular x y) : W.toAffine.CoordinateRing →+* M :=
  (quotientXYIdealEquiv h.1).toRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk (XYIdeal W.toAffine x (C y)))

theorem value_zero (h : W.toAffine.Nonsingular x y) (f : W.toAffine.CoordinateRing) :
    value h f = 0 ↔ f ∈ atPoint (Point.some h) := by
  change (quotientXYIdealEquiv h.1) (Ideal.Quotient.mk _ f) = 0 ↔ _
  rw [map_eq_zero_iff _ (quotientXYIdealEquiv h.1).injective]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem value_scalar (h : W.toAffine.Nonsingular x y) (a : M) : value h (scalar W a) = a :=
  (quotientXYIdealEquiv h.1).commutes a

theorem value_X (h : W.toAffine.Nonsingular x y) : value h (coordX W) = x := by
  have he : coordX W - scalar W x = XClass W.toAffine x := by
    rw [coordX,scalar_eq,XClass,map_sub,map_sub]
  refine Eq.trans ?_ (value_scalar h x)
  rw [← sub_eq_zero,← map_sub,he,value_zero]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem value_Y (h : W.toAffine.Nonsingular x y) : value h (coordY W) = y := by
  have he : coordY W - scalar W y = YClass W.toAffine (C y) := by
    rw [coordY,scalar_eq,YClass,map_sub]
  refine Eq.trans ?_ (value_scalar h y)
  rw [← sub_eq_zero,← map_sub,he,value_zero]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem cubic_eq (W : WeierstrassCurve M) :
    coordY W ^ 2 + (scalar W W.a₁ * coordX W + scalar W W.a₃) * coordY W =
      coordX W ^ 3 + scalar W W.a₂ * coordX W ^ 2 + scalar W W.a₄ * coordX W + scalar W W.a₆ := by
  have he : mk W.toAffine W.toAffine.polynomial = 0 := AdjoinRoot.mk_self
  simp only [polynomial,map_sub,map_add,map_mul,map_pow] at he
  exact sub_eq_zero.mp he

end
end Septic.Cubic
