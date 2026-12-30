import Septic.MotionsIncidenceDomain

/-! Записка 61. §6. Внутренние координаты и порождение поля точки сечения. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}

omit [Fintype I] [Fintype J] in
theorem cut_generation (k : Type) [Field k] [Algebra k M] (A : I × J → M) (z : I → M) :
    adjoin k (Set.range (cutMatrix k A z) ∪ Set.range (cutCoords k A z)) = ⊤ := by
  let N := cutPoint k A z
  let e : N →ₐ[k] M := (N.restrictScalars k).val
  apply IntermediateField.map_injective e
  rw [adjoin_map,Set.image_union,← Set.range_comp,← Set.range_comp]
  rw [show e ∘ cutMatrix k A z = A from rfl,show e ∘ cutCoords k A z = z from rfl]
  have he : N.restrictScalars k = adjoin k (Set.range A ∪ Set.range z) := by
    rw [show N = cutPoint k A z from rfl,cutPoint,cutBase,adjoin_adjoin_left]
  rw [← he]
  ext w
  exact ⟨fun hw => ⟨⟨w,hw⟩,trivial,rfl⟩,by rintro ⟨b,_,rfl⟩;exact b.property⟩

omit [Fintype I] in
theorem Incident.internal (h : Incident H A z) :
    Incident H (cutMatrix k A z) (cutCoords k A z) := by
  intro i
  let e : cutPoint k A z →ₐ[k] M := ((cutPoint k A z).restrictScalars k).val
  apply e.injective
  rw [map_sum,map_zero]
  refine Eq.trans (sum_congr rfl fun q _ => ?_) (h i)
  rw [map_mul]
  exact congrArg (fun u => A (i,q) * u) (comp_aeval_apply (cutCoords k A z) e (H q))

end Septic.Motions
