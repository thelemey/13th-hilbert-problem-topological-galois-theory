import Septic.MotionsFreeColumn
import Septic.IntegralProduct

/-! Записка 61. §6. Размерность образа в карте не зависит от поля, содержащего координаты. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

noncomputable def imageDimension (F : Type) [Field F] [Algebra F M]
    (v : J → M) (j : J) : Cardinal :=
  Algebra.trdeg F (adjoin F (Set.range (fun q => v q / v j)))

omit [Fintype J] in
theorem imageDimension_map {N : Type} [Field N] [Algebra F N]
    (e : M →ₐ[F] N) (v : J → M) (j : J) :
    imageDimension F (e ∘ v) j = imageDimension F v j := by
  have he : (fun q => (e ∘ v) q / (e ∘ v) j) = e ∘ (fun q => v q / v j) := by
    funext l; simp only [Function.comp_apply,map_div₀]
  unfold imageDimension
  rw [he,Set.range_comp,← adjoin_map,((adjoin F _).equivMap e).trdeg_eq]

omit [Fintype I] [Fintype J] in
theorem imageDimension_aeval {N : Type} [Field N] [Algebra k N]
    [Algebra F N] [IsScalarTower F k N] (e : M →ₐ[k] N)
    (H : J → MvPolynomial I k) (z : I → M) (j : J) :
    imageDimension F (fun q => aeval (e ∘ z) (H q)) j =
      imageDimension F (fun q => aeval z (H q)) j := by
  rw [← imageDimension_map (e.restrictScalars F) (fun q => aeval z (H q))]
  congr 1
  funext l
  exact (comp_aeval_apply z e (H l)).symm

end Septic.Motions
