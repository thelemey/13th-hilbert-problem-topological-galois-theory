import Septic.CurveIndexLinearOrbit
import Septic.CurveIndexSurfaceGeometric
import Septic.CurveIndexSurfaceFinite
import Septic.CurveIndexSurfaceLift

/-! Записка 04. §7, лемма 4. Транзитивность на сечении после алгебраического замыкания констант с матрицей. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions
open scoped Classical IntermediateField TensorProduct
variable {k M J U : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {r : ℕ} {A B : Fin r × J → M} {z w : U → M} {H : J → MvPolynomial U k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
variable {C₀ : Type} [Field C₀] [Algebra C₀ M] {P : Ideal (MvPolynomial U C₀)}

theorem Meets.affine_orbit [Finite U] [CharZero M] [IsAlgClosed F] [IsAlgClosed C₀] [IsAlgClosed M]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0) (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hi : AlgebraicIndependent k A) (hp : P.IsPrime)
    (hd : BoundedCoordinates r (vanishingIdeal F (zeroLocus M P)))
    (hz : z ∈ zeroLocus M P) (hy : w ∈ zeroLocus M P)
    (hr : (r : Cardinal) + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    ∃ σ : M ≃ₐ[geometricBase F k A] M, σ ∘ z = w := by
  have hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #(Fin r) := by
    rw [mk_fin]
    exact variety_bound (point_relations hz) (geometric_bound hp hd)
  obtain ⟨f,hf⟩ := h.variety_orbit hj hw hj' hi (mk_fin r) hp hd hz hy
  obtain ⟨e,he⟩ := h.extend hj hi hb (F:=F) (by rwa [mk_fin]) f
  letI := h.finite hj hi hb
  letI := point_finite (z:=z) (geometricBase F k A)
  exact point_conjugate e (he.trans hf)

end Septic.CurveIndex
