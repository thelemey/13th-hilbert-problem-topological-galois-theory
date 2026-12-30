import Septic.CurveIndexSurfaceDomain
import Septic.MotionsCutBertini

/-! Записка 04. §7. Целостность над полем констант с матрицей для сечений конуса. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.full_domain [IsAlgClosed F]
    [Algebra F (fullPoint k A z)] [IsScalarTower F k (fullPoint k A z)] (h : Meets H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    MatrixIntegral F (fullMatrix k A z) := by
  let N := fullPoint k A z
  let e : N →ₐ[k] M := (N.restrictScalars k).val
  have hn : aeval (innerPoint (cutBase k A) z) (H j) ≠ 0 := by
    intro he
    have hu := comp_aeval_apply (innerPoint (cutBase k A) z) e (H j)
    rw [he,map_zero] at hu
    exact hj hu.symm
  have hd : #I + 1 ≤ imageDimension F (fun q => aeval (innerPoint (cutBase k A) z) (H q)) j := by
    rw [← imageDimension_aeval e H (innerPoint (cutBase k A) z) j]
    exact hr
  have hu : Algebra.trdeg k (adjoin k (Set.range (innerPoint (cutBase k A) z))) ≤ #I := by
    rw [((adjoin k _).equivMap e).trdeg_eq,adjoin_map,← Set.range_comp]
    exact hb
  exact h.internal.over_matrix hn (AlgebraicIndependent.of_comp e hi) (full_generation k A z) hu hd

end Septic.CurveIndex
