import Septic.CurveIndexSurfaceFrameRank
import Septic.CurveIndexSurfaceLift

/-! Записка 04. §7. Транзитивность на решениях расширенной системы с фиксацией геометрических констант. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}

theorem frame_orbit [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none))
    {y : Fin 7 → M}
    (hy : y ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) :
    ∃ σ : M ≃ₐ[geometricBase F k (frameRows A)] M, σ ∘ x = y := by
  letI := (frame_degree hi hv hq hx).1
  have hr := Meets.cone_rank (m:=4) (r:=3) hx.1 hx.2.1 hx.2.2 (frame_independent hi)
  obtain ⟨f,hf⟩ := Meets.geometric_orbit (m:=4) (r:=3) hx.1 hx.2.1 hy.1 hy.2.1
    hx.2.2 hy.2.2 (frame_independent hi)
    (fun D hD => by
      letI : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
      exact surface_prime D) (F:=F)
    (by simpa using frame_rank hq hv (x:=x) (by simpa using hr.ge))
  exact point_conjugate f hf

end Septic.CurveIndex
