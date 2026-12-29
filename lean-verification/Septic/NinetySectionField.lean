import Septic.NinetySmaller
import Septic.ProductInside

/-! Записка 52. Реализация общего сечения в заданном алгебраически замкнутом надполе с вычислением степени. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped IntermediateField
variable {A P T Ω : Type} [Field A] [Field P] [Field T] [Field Ω]
    [Algebra A T] [Algebra A P] [Algebra P Ω] [Algebra A Ω] [IsScalarTower A P Ω]

theorem section_field [CharZero A] [Algebra.IsAlgebraic A T]
    (hc : algebraicClosure A P = ⊥) (j : T →ₐ[A] Ω) :
    ∃ (N : IntermediateField P Ω) (i : T →ₐ[A] N),
      adjoin P (Set.range j) = N ∧ adjoin P (Set.range i) = ⊤ ∧
      (∀ a, (i a).val = j a) ∧ finrank P N = finrank A T := by
  obtain ⟨N,e,hN,_⟩ := tensor_inside hc j
  have hd := tensor_degree e
  subst N
  let L := adjoin P (Set.range j)
  let i : T →ₐ[A] L := j.codRestrict (L.restrictScalars A).toSubalgebra
    (fun a => subset_adjoin P _ (Set.mem_range_self a))
  refine ⟨L,i,rfl,?_,fun _ => rfl,hd⟩
  apply lift_injective L
  rw [lift_adjoin,lift_top,← Set.range_comp]
  rfl

end Septic.Ninety
