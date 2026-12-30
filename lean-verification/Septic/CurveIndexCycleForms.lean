import Septic.CurveIndexTurns
import Septic.ThresholdFanoMarks

/-! Записка 04. §6. Цикловые типы порядков 3 и 6 и нечётный элемент централизатора двойной тройки. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm QuarticMotion
open scoped Classical
variable {p : ℕ} {t : Perm Label}

theorem three_shapes {a : A7} (ha : orderOf a = 3) :
    a.val.cycleType = {3} ∨ a.val.cycleType = {3,3} := by
  obtain ⟨i,hi⟩ := some_class a.val
  have hh := (isConj_iff_cycleType_eq.mp hi).symm.trans (representative_type i)
  rw [← Subgroup.orderOf_coe,← lcm_cycleType,hh] at ha
  have hs := mem_alternatingGroup.mp a.property
  rw [sign_of_cycleType,hh] at hs
  rw [hh]
  exact (by decide +kernel : ∀ i, (classType i).lcm = 3 →
    (-1:ℤˣ)^((classType i).sum + (classType i).card) = 1 →
    classType i = {3} ∨ classType i = {3,3}) i ha hs

def sixPerm : Perm Label := swap 0 1 * swap 2 3 * swap 4 5 * swap 5 6

theorem six_shape {a : A7} (ha : orderOf a = 6) : IsConj sixPerm a.val := by
  obtain ⟨i,hi⟩ := some_class a.val
  have hh := (isConj_iff_cycleType_eq.mp hi).symm.trans (representative_type i)
  rw [← Subgroup.orderOf_coe,← lcm_cycleType,hh] at ha
  have hs := mem_alternatingGroup.mp a.property
  rw [sign_of_cycleType,hh] at hs
  have he : i = 6 := (by decide +kernel : ∀ i, (classType i).lcm = 6 →
    (-1:ℤˣ)^((classType i).sum + (classType i).card) = 1 → i = 6) i ha hs
  subst i
  exact hi

theorem six_square {a : A7} (ha : orderOf a = 6) : (a.val^2).cycleType = {3} := by
  have hh : (sixPerm^2).cycleType = {3} := by decide +kernel
  exact (isConj_iff_cycleType_eq.mp ((six_shape ha).pow 2)).symm.trans hh

theorem odd_double (ht : t.cycleType = {3,3}) :
    ∃ b : Perm Label, sign b = -1 ∧ Commute t b := by
  let c : Perm Label := swap 1 2 * swap 3 4 * swap 5 6
  have hs : sign c = -1 := by
    unfold c
    rw [map_mul,map_mul,sign_swap (by decide),sign_swap (by decide),sign_swap (by decide)]
    decide
  have hc : Threshold.Fano.g3 * c = c * Threshold.Fano.g3 := by unfold c;decide
  obtain ⟨g,rfl⟩ := isConj_iff.mp
    (isConj_iff_cycleType_eq.mpr (Threshold.Fano.type_three.trans ht.symm))
  refine ⟨g*c*g⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hs,mul_comm (sign g),mul_assoc,mul_inv_cancel,mul_one]
  show g * Threshold.Fano.g3 * g⁻¹ * (g*c*g⁻¹) = g*c*g⁻¹ * (g * Threshold.Fano.g3 * g⁻¹)
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc Threshold.Fano.g3,hc,mul_assoc]

end Septic.CurveIndex
