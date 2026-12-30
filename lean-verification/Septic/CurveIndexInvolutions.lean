import Septic.CurveIndexConjugators
import Septic.QuarticMotionClassCard
import Septic.ThresholdTypes
import Septic.ThresholdFanoMarks

/-! Записка 04. §6. Двойные транспозиции образуют один класс, каждый слой сопряжения содержит не менее 24 элементов. -/
namespace Septic.CurveIndex
open Finset Equiv Equiv.Perm QuarticMotion
open scoped Classical
variable {t a : A7}

theorem involution_type (ht : orderOf t = 2) : t.val.cycleType = 2 ::ₘ {2} := by
  have hh := Threshold.shape t
  unfold Threshold.Shape at hh
  exact Threshold.Fano.twice (by decide : Nat.Prime 2)
    ((Subgroup.orderOf_coe t).trans ht) (by omega)

theorem conjugate_two (ht : orderOf t = 2) (ha : orderOf a = 2) : IsConj t a := by
  apply alternatingGroup.isConj_of
  · exact isConj_iff_cycleType_eq.mpr ((involution_type ht).trans (involution_type ha).symm)
  rw [← sum_cycleType,involution_type ht,Fintype.card_fin]
  decide

noncomputable def involutions : Finset A7 := univ.filter (fun t => orderOf t = 2)

theorem involutions_bound : involutions.card ≤ 105 := by
  have hh : (classFiber 2).card = 105 := (class_card _).trans rfl
  rw [← hh]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,involution_type (mem_filter.mp ht).2⟩

theorem at_least_24 (ht : orderOf t = 2) (ha : orderOf a = 2) :
    24 ≤ (conjFiber t a).card := by
  have hs (g : A7) : g⁻¹ * t * g ∈ involutions := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [MulAut.conj_apply,inv_inv] using ((MulAut.conj g⁻¹).orderOf_eq t).trans ht
  have hb := (many_conjugators t hs fun x hx => conjugate_two (mem_filter.mp hx).2 ha).trans
    (Nat.mul_le_mul_right _ involutions_bound)
  rw [order_A7] at hb
  omega

end Septic.CurveIndex
