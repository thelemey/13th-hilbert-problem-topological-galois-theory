import Septic.MotionsBaseChangePoint

/-! Записка 61. §6. Сопряжённость всех точек и неизменность степени при алгебраическом замыкании констант с матрицей. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField Cardinal
open scoped Classical IntermediateField TensorProduct
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z : I → M} {H : J → MvPolynomial I k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

set_option maxHeartbeats 850000 in
theorem Incident.geometric_extend [CharZero M] [IsAlgClosed F] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j)
    (f : cutPoint k A z →ₐ[cutBase k A] M) :
    ∃ r : geometricPoint F k A z →ₐ[geometricBase F k A] M,
      r ∘ innerPoint (geometricBase F k A) z = f ∘ cutCoords k A z := by
  let N := cutPoint k A z
  letI : Algebra F N := ((algebraMap k N).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F k N := IsScalarTower.of_algebraMap_eq
    (R:=F) (S:=k) (A:=N) fun _ => rfl
  exact geometric_extension (h.cut_domain hj hi hr) f

theorem Incident.geometric_solutions [CharZero M] [IsAlgClosed F] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j)
    {w : I → M} (hw : w ∈ cutSolutions H A) :
    ∃ r : geometricPoint F k A z →ₐ[geometricBase F k A] M,
      r ∘ innerPoint (geometricBase F k A) z = w := by
  obtain ⟨f,hf⟩ := h.embeddings hj hw.1 (cut_pivot hj hi hw) hi
  obtain ⟨r,he⟩ := h.geometric_extend hj hi hr f
  exact ⟨r,he.trans hf⟩

theorem Incident.geometric_degree [IsAlgClosed M] [CharZero M] [IsAlgClosed F] (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hi : AlgebraicIndependent k A)
    (hr : #I + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    FiniteDimensional (geometricBase F k A) (geometricPoint F k A z) ∧
    Module.finrank (geometricBase F k A) (geometricPoint F k A z) =
      Nat.card (cutSolutions H A) := by
  letI : FiniteDimensional (cutBase k A) (adjoin (cutBase k A) (Set.range z)) := h.finite hj hi
  rw [h.count hj hi]
  exact ⟨point_finite (z:=z) (geometricBase F k A),
    point_degree (z:=z) (geometricBase F k A) (h.geometric_extend hj hi hr)⟩

end Septic.Motions
