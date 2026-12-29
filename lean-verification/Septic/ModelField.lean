import Septic.OrbitGenus
import Septic.GeneratedCover
import Septic.ExhaustPoles

/-! Записка 49, §7. Короткая модель с отмеченной общей точкой. Порядки координат на бесконечности. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm

structure ModelField (p : F) (x y : M) : Prop where
  good : p ≠ 0 ∧ p ≠ 1728
  point : ((model p).baseChange M).toAffine.Nonsingular x y
  moves : Transcendental F x
  generated : PairGenerates F x y

namespace ModelField
variable (h : ModelField p x y)
include h

theorem equation :
    y^2 = x^3+3*algebraMap F M (p/(1728-p))*x+2*algebraMap F M (p/(1728-p)) := by
  simpa only [map_div₀,map_sub,map_ofNat] using equation_model h.point

theorem nz : y ≠ 0 := by
  intro hy
  exact avoids_cubic h.moves (isAlgebraic_algebraMap (A := M) (p/(1728-p)))
    (h.equation.symm.trans (by rw [hy]; ring))

theorem quadratic : CurveField F M ∧ finrank F⟮x⟯ M ≤ 2 := by
  apply quadratic_curve h.generated h.moves
  rw [h.equation]
  have hx := mem_adjoin_simple_self F x
  have ha := F⟮x⟯.algebraMap_mem (p/(1728-p))
  exact add_mem (add_mem (pow_mem hx _) (mul_mem (mul_mem (by norm_num) ha) hx))
    (mul_mem (by norm_num) ha)

theorem integral (hv : CurvePlace F v) (hx : v x ≤ 1) : v y ≤ 1 := by
  by_contra! hh
  have ht : 1 < v (y^2) := by rw [map_pow]; exact one_lt_pow₀ hh (by decide)
  have he : x^3+3*algebraMap F M (p/(1728-p))*x+2*algebraMap F M (p/(1728-p)) ∈
      v.valuationSubring := by
    have hu : algebraMap F M (p/(1728-p)) ∈ v.valuationSubring := hv.2 _
    have hx' : x ∈ v.valuationSubring := hx
    exact add_mem (add_mem (pow_mem hx' _) (mul_mem (mul_mem (by norm_num) hu) hx'))
      (mul_mem (by norm_num) hu)
  rw [h.equation] at ht
  exact ht.not_ge he

theorem infinity [IsAlgClosed F] [CharZero M] :
    ∃ v, CurvePlace F v ∧ SinglePole F v 2 x ∧ SinglePole F v 3 y := by
  obtain ⟨hc,hb⟩ := h.quadratic
  obtain ⟨v,hv,ho⟩ := hc.pole_exists h.moves
  have hx : x ≠ 0 := fun hz => h.moves (hz.symm ▸ isAlgebraic_zero)
  have hm := speed_pole hv (hv.2 _) ((order_neg _ hx).mp ho) h.nz h.equation
  have hs := hc.exhaust_poles h.moves hv (by decide : 0 < 2) hb (by omega)
  have := hs.2.1
  exact ⟨v,hv,hs,h.nz,by omega,fun w hw hn => h.integral hw (hs.2.2 w hw hn)⟩

end ModelField

end Septic.Pic
