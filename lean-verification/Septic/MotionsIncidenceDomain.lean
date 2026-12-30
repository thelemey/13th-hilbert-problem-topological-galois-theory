import Septic.MotionsImageDimension

/-! Записка 61. §6. Целостность квадрата поля инцидентности над полем констант и матрицы. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

set_option maxHeartbeats 600000 in
theorem Incident.over_matrix [IsAlgClosed F] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hg : adjoin k (Set.range A ∪ Set.range z) = ⊤)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    IsDomain (M ⊗[adjoin F (Set.range A)] M) := by
  let E := adjoin k (Set.range z)
  let u (i : I) : E := ⟨z i,subset_adjoin k _ (Set.mem_range_self i)⟩
  let v (q : J) := aeval u (H q)
  have he (q : J) : algebraMap E M (v q) = aeval z (H q) := comp_aeval_apply u E.val _
  have ht : Through A v := by
    intro i
    simp only [he]
    exact h i
  have hn : v j ≠ 0 := by
    intro e
    rw [← he,e,map_zero] at hj
    exact hj rfl
  have hu : #I + 1 ≤ imageDimension F v j := by
    unfold v
    rw [← imageDimension_aeval E.val H u j]
    exact hr
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (S:=E) fun x => by
    rw [IsScalarTower.algebraMap_apply F k E,← IsScalarTower.algebraMap_apply k E M,
      ← IsScalarTower.algebraMap_apply F k M]
  letI := integral_product F E E
  exact ht.domain_of_rank hn hu (h.free hj hi) (h.free_generate hj hg)

end Septic.Motions
