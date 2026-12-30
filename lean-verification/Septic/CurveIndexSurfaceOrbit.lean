import Septic.CurveIndexSurfaceRank
import Septic.CurveIndexSurfaceGeometric

/-! Записка 04. §7. Геометрическая сопряжённость точек сечения конуса. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial IntermediateField Cardinal Motions Cost
open scoped Classical IntermediateField TensorProduct
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J]
    {m r : ℕ} {A : Fin r × J → M} {z w : Fin (m+r) → M}
    {H : J → MvPolynomial (Fin (m+r)) k} {j : J}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]

theorem Meets.geometric_orbit [CharZero M] [IsAlgClosed M] [IsAlgClosed F]
    (h : Meets H A z) (hj : aeval z (H j) ≠ 0)
    (hw : Meets H A w) (hj' : aeval w (H j) ≠ 0)
    (hz : Moments m z) (hw' : Moments m w) (hi : AlgebraicIndependent k A)
    (hp : ∀ D : IntermediateField k M, IsAlgClosed D → (coneIdeal D m r).IsPrime)
    (hr : (r : Cardinal) + 1 ≤ imageDimension F (fun q => aeval z (H q)) j) :
    ∃ f : adjoin (geometricBase F k A) (Set.range z) →ₐ[geometricBase F k A] M,
      f ∘ innerPoint (geometricBase F k A) z = w := by
  obtain ⟨f,hf⟩ := h.conjugates hj hw hj' hz hw' hi hp
  have hb : Algebra.trdeg k (adjoin k (Set.range z)) ≤ #(Fin r) := by
    rw [mk_fin,h.cone_rank hj hz hi]
  obtain ⟨u,hu⟩ := h.extend hj hi hb (F:=F) (by rwa [mk_fin]) f
  exact ⟨u,hu.trans hf⟩

end Septic.CurveIndex
