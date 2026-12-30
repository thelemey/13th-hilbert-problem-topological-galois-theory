import Septic.CurveIndexSurfaceSolutions
import Septic.CurveIndexSurfaceOrbit
import Septic.MotionsBaseChangePoint

/-! Записка 04. §7. Сохранение числа и степени решений после замыкания поля констант с матрицей. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.geometric_length [IsAlgClosed M] [CharZero M] [IsAlgClosed F]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hz : Moments m z) (hi : AlgebraicIndependent k A)
    (hp : ∀ D : IntermediateField k M, IsAlgClosed D → (coneIdeal D m r).IsPrime)
    (hr : (r : Cardinal) + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    FiniteDimensional (geometricBase F k A) (adjoin (geometricBase F k A) (Set.range z)) ∧
    Module.finrank (geometricBase F k A) (adjoin (geometricBase F k A) (Set.range z)) =
      Nat.card (coneSolutions m H A j) := by
  have hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #(Fin r) := by
    rw [mk_fin,h.cone_rank hj hz hi]
  letI := h.finite hj hi hb
  rw [h.count hj hz hi hp]
  exact ⟨point_finite (z:=z) (geometricBase F k A),
    point_degree (z:=z) (geometricBase F k A) (h.extend hj hi hb (by rwa [mk_fin]))⟩

end Septic.CurveIndex
