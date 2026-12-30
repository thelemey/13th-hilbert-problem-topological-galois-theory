import Septic.CurveIndexSurfaceFreeColumn
import Septic.MotionsIncidenceDomain

/-! Записка 04. §7. Геометрическая целостность через размерность образа линейной системы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.over_matrix [IsAlgClosed F] (h : Meets H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hg : adjoin k (Set.range A ∪ Set.range z) = ⊤)
    (hd : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    IsDomain (M ⊗[adjoin F (Set.range A)] M) := by
  let E := adjoin k (Set.range z)
  let u (i : U) : E := ⟨z i,subset_adjoin k _ (Set.mem_range_self i)⟩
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
  exact ht.domain_of_rank hn hu (h.free hj hi hd) (h.free_generate hj hg)

end Septic.CurveIndex
