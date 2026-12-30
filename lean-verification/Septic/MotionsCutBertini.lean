import Septic.MotionsCutGeneration

/-! Записка 61. §6. Поле точки общего сечения над полем матрицы с исходными константами. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

def MatrixIntegral (F : Type) [Field F] [Algebra F M] (A : I × J → M) : Prop :=
  IsDomain (M ⊗[adjoin F (Set.range A)] M)

omit [Fintype I] [Fintype J] in
theorem MatrixIntegral.closed (h : MatrixIntegral F A) :
    algebraicClosure (adjoin F (Set.range A)) M = ⊥ := by
  unfold MatrixIntegral at h
  exact closed_of_tensor_domain

set_option maxHeartbeats 900000 in
theorem Incident.cut_domain [IsAlgClosed F]
    [Algebra F (cutPoint k A z)] [IsScalarTower F k (cutPoint k A z)] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    MatrixIntegral F (cutMatrix k A z) := by
  let N := cutPoint k A z
  let e : N →ₐ[k] M := (N.restrictScalars k).val
  have hn : aeval (cutCoords k A z) (H j) ≠ 0 := by
    intro he
    have hu := comp_aeval_apply (cutCoords k A z) e (H j)
    rw [he,map_zero] at hu
    exact hj hu.symm
  have hd : #I + 1 ≤ imageDimension F (fun q => aeval (cutCoords k A z) (H q)) j := by
    rw [← imageDimension_aeval e H (cutCoords k A z) j]
    exact hr
  exact h.internal.over_matrix hn (AlgebraicIndependent.of_comp e hi) (cut_generation k A z) hd

theorem Incident.cut_bertini [IsAlgClosed F]
    [Algebra F (cutPoint k A z)] [IsScalarTower F k (cutPoint k A z)] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    algebraicClosure (adjoin F (Set.range (cutMatrix k A z))) (cutPoint k A z) = ⊥ :=
  (h.cut_domain hj hi hr).closed

end Septic.Motions
