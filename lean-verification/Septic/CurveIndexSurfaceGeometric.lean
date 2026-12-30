import Septic.CurveIndexSurfaceBertini
import Septic.MotionsGeometricBase

/-! Записка 04. §7. Продолжение вложений при алгебраическом замыкании поля констант с матрицей. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M I J U : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A B : I × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

omit [Fintype I] [Fintype J] in
theorem full_extension [CharZero M]
    [Algebra F (fullPoint k A z)] [IsScalarTower F k (fullPoint k A z)]
    (h : MatrixIntegral F (fullMatrix k A z)) (f : fullPoint k A z →ₐ[cutBase k A] M) :
    ∃ r : adjoin (geometricBase F k A) (Set.range z) →ₐ[geometricBase F k A] M,
      r ∘ innerPoint (geometricBase F k A) z = f ∘ innerPoint (cutBase k A) z := by
  let N := fullPoint k A z
  let u : N →ₐ[F] M := (f.restrictScalars k).restrictScalars F
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=N) (A:=M) fun a => by
    rw [IsScalarTower.algebraMap_apply F k N,IsScalarTower.algebraMap_apply F k M]
    rfl
  have hu : u ∘ fullMatrix k A z = algebraMap N M ∘ fullMatrix k A z :=
    funext fun p => f.commutes (⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩ : cutBase k A)
  obtain ⟨T,g,hg,hs⟩ := h.extend u hu
  exact restrict_embedding {b : M | IsAlgebraic (cutBase F A) b}
    (innerPoint (cutBase k A) z) f T g hg hs


theorem Meets.extend [CharZero M] [IsAlgClosed F] (h : Meets H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #I)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j)
    (f : fullPoint k A z →ₐ[cutBase k A] M) :
    ∃ r : adjoin (geometricBase F k A) (Set.range z) →ₐ[geometricBase F k A] M,
      r ∘ innerPoint (geometricBase F k A) z = f ∘ innerPoint (cutBase k A) z := by
  let N := fullPoint k A z
  letI : Algebra F N := ((algebraMap k N).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F k N := IsScalarTower.of_algebraMap_eq
    (R:=F) (S:=k) (A:=N) fun _ => rfl
  exact full_extension (h.full_domain hj hi hb hr) f

end Septic.CurveIndex
