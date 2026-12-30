import Septic.CurveIndexSurfaceSpecial
import Septic.CurveIndexSurfaceFreeColumn

/-! Записка 04. §7. Независимость матрицы над меньшим полем, содержащим координаты точки. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.matrix_over_point (h : Meets H A z)
    (hj : aeval z (H j) = 1) (hi : AlgebraicIndependent k A)
    (hr : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I)
    {s : I → {l : J // l ≠ j}}
    (hs : AlgebraicIndependent (adjoin F (Set.range z)) (fun i => aeval z (H (s i).val))) :
    AlgebraicIndependent (adjoin F (Set.range z)) A := by
  let E := adjoin k (Set.range z)
  let D := adjoin F (Set.range z)
  have hl : D ≤ E.restrictScalars F := adjoin_le_iff.mpr (subset_adjoin k _)
  letI : Algebra D E := (inclusion hl).toAlgebra
  letI : IsScalarTower D E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v (l) := aeval (innerPoint k z) (H l)
  have he (l) : algebraMap E M (v l) = aeval z (H l) :=
    comp_aeval_apply (innerPoint k z) E.val (H l)
  have hv : Through A v := by
    intro i
    exact (sum_congr rfl fun l _ => congrArg (fun a => A (i,l)*a) (he l)).trans (h i)
  have hu : v j = 1 := (algebraMap E M).injective (by rw [he,hj,map_one])
  have ht : AlgebraicIndependent D (fun i => v (s i).val) := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom D E M)
    change AlgebraicIndependent D (fun i => algebraMap E M (v (s i).val))
    simp only [he]
    exact hs
  exact independent_through (D:=D) (s:=s) hv hu ht
    (h.free (ne_of_eq_of_ne hj one_ne_zero) hi hr)

end Septic.CurveIndex
