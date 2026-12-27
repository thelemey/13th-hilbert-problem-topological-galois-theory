import Septic.FunctionGenus
import Septic.FiniteLayer

/-! Записка 47. Порядки на двойном накрытии с тремя простыми
конечными корнями и точкой ветвления на бесконечности. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

def layerValue (x : M) (a : F) : M := algebraMap F M a - x

structure CubicCover (x y : M) (s a b c : F) : Prop where
  parameter : Transcendental F x
  scale : s ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  equation : y^2 = algebraMap F M s * layerValue x a * layerValue x b * layerValue x c

namespace CubicCover

theorem rotate (h : CubicCover x y s a b c) : CubicCover x y s b c a :=
  ⟨h.parameter,h.scale,h.bc,h.ab.symm,h.ac.symm,by rw [h.equation]; ring⟩

theorem factor_ne (h : CubicCover x y s a b c) (u : F) : layerValue x u ≠ 0 :=
  fun he => shift_transcendental h.parameter u (by
    change IsAlgebraic F (layerValue x u); rw [he]; exact isAlgebraic_zero)

theorem parameter_ne (h : CubicCover x y s a b c) : x ≠ 0 :=
  fun he => h.parameter (by rw [he]; exact isAlgebraic_zero)

theorem nonzero (h : CubicCover x y s a b c) : y ≠ 0 := by
  have hn : y^2 ≠ 0 := by
    rw [h.equation]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      ((map_ne_zero_iff _ (algebraMap F M).injective).mpr h.scale)
      (h.factor_ne a)) (h.factor_ne b)) (h.factor_ne c)
  exact fun he => hn (by rw [he]; ring)

theorem orders (h : CubicCover x y s a b c) (hv : CurvePlace F v) :
    2 * placeOrder v y = placeOrder v (layerValue x a) +
      placeOrder v (layerValue x b) + placeOrder v (layerValue x c) := by
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr h.scale
  have ha := mul_ne_zero hn (h.factor_ne a)
  rw [← order_square v h.nonzero,h.equation,order_mul v (mul_ne_zero ha (h.factor_ne b))
    (h.factor_ne c),order_mul v ha (h.factor_ne b),order_mul v hn (h.factor_ne a),
    hv.constant_order,zero_add]

theorem pole (h : CubicCover x y s a b c) (hv : CurvePlace F v) (hp : placeOrder v x < 0) :
    2 * placeOrder v y = 3 * placeOrder v x ∧ placeOrder v x ≤ -2 := by
  have he (u : F) : placeOrder v (layerValue x u) = placeOrder v x := by
    have hl := (hv.2 u).trans_lt ((order_neg v h.parameter_ne).mp hp)
    rw [placeOrder,layerValue,v.map_sub_eq_of_lt_right hl,placeOrder]
  have ho := h.orders hv
  rw [he,he,he] at ho
  omega

theorem regular (h : CubicCover x y s a b c) (hv : CurvePlace F v) (hp : v x ≤ 1) :
    v y ≤ 1 := by
  have he (u : F) : 0 ≤ placeOrder v (layerValue x u) :=
    order_nonneg _ (v.map_sub_le (hv.2 u) hp)
  have ho := h.orders hv
  by_contra! hh
  have := order_of_pole v hh
  have := he a
  have := he b
  have := he c
  omega

end CubicCover
end Septic.Diagram
