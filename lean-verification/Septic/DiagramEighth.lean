import Septic.DiagramThree

/-! Записка 47. Формула второй координаты остаточной точки.
Ненулевой минор даёт также единственность решения. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]

theorem common_quad (v w : Row R) {t : R} (hv : quad v t = 0) (hw : quad w t = 0) :
    normal v w 0 * t = normal v w 1 ∧ normal v w 0 * t^2 = normal v w 2 := by
  simp only [quad] at hv hw
  simp [normal]
  constructor
  · linear_combination w 2 * hv - v 2 * hw
  · linear_combination v 1 * hw - w 1 * hv

theorem common_quad_unique (v w : Row R) {t u : R} (h : IsUnit (normal v w 0))
    (ht : quad v t = 0) (ht' : quad w t = 0)
    (hu : quad v u = 0) (hu' : quad w u = 0) : t = u :=
  h.mul_left_cancel ((common_quad v w ht ht').1.trans (common_quad v w hu hu').1.symm)

namespace Sample

theorem eighth_unique (y : J) :
    atPair leftForm eighthX y = 0 ∧ atPair rightForm eighthX y = 0 ↔ y = eighthT := by
  refine ⟨fun h => ?_,by rintro rfl; exact eighth_common⟩
  exact common_quad_unique (specialize leftForm eighthX) (specialize rightForm eighthX)
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr eighth_minor))
    h.1 h.2 eighth_common.1 eighth_common.2

end Sample
end Septic.Diagram
