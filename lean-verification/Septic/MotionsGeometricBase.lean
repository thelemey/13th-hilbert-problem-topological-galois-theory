import Septic.MotionsMatrixConstants
import Septic.MotionsIncidenceFinite

/-! Записка 61. §6. Продолжение каждого вложения поля точки на алгебраически замкнутые константы. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

noncomputable def geometricBase (F k : Type) [Field F] [Field k]
    [Algebra F M] [Algebra k M] (A : I × J → M) :=
  adjoin (cutBase k A) {b : M | IsAlgebraic (cutBase F A) b}

noncomputable def geometricPoint (F k : Type) [Field F] [Field k]
    [Algebra F M] [Algebra k M] (A : I × J → M) (z : I → M) :=
  adjoin (geometricBase F k A) (Set.range z)

set_option maxHeartbeats 900000 in
omit [Fintype I] [Fintype J] in
theorem geometric_extension [CharZero M]
    [Algebra F (cutPoint k A z)] [IsScalarTower F k (cutPoint k A z)]
    (h : MatrixIntegral F (cutMatrix k A z)) (f : cutPoint k A z →ₐ[cutBase k A] M) :
    ∃ r : geometricPoint F k A z →ₐ[geometricBase F k A] M,
      r ∘ innerPoint (geometricBase F k A) z = f ∘ cutCoords k A z := by
  let N := cutPoint k A z
  let u : N →ₐ[F] M := (f.restrictScalars k).restrictScalars F
  letI : IsScalarTower F N M := IsScalarTower.of_algebraMap_eq (S:=N) fun a => by
    rw [IsScalarTower.algebraMap_apply F k N,← IsScalarTower.algebraMap_apply k N M,
      ← IsScalarTower.algebraMap_apply F k M]
  have hu : u ∘ cutMatrix k A z = algebraMap N M ∘ cutMatrix k A z :=
    funext fun p => f.commutes (⟨A p,subset_adjoin _ _ (Set.mem_range_self p)⟩ : cutBase k A)
  obtain ⟨T,g,hg,hs⟩ := h.extend u hu
  exact restrict_embedding {b : M | IsAlgebraic (cutBase F A) b}
    (cutCoords k A z) f T g hg hs

end Septic.Motions
