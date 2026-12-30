import Septic.CurveIndexSurfaceFrameOrbit
import Septic.MotionsRecoverMotion

/-! Записка 04. §7. Транзитивность над исходным полем корней при возвращении констант. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}
variable {C₀ E : Type} [Field C₀] [Field E] [Algebra F C₀] [Algebra C₀ E]
    [Algebra k E] [Algebra E M] [Algebra C₀ M] [IsScalarTower F C₀ M]
    [IsScalarTower C₀ E M] [IsScalarTower k E M] {v : Fin 3 × FrameSlot → C₀}

theorem real_orbit [CharZero k] [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : frameRows A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none))
    {y : Fin 7 → M}
    (hy : y ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) :
    ∃ σ : M ≃ₐ[E] M, σ ∘ x = y := by
  obtain ⟨τ,hτ⟩ := frame_orbit hi hv hq hx hy
  let L := cutBase k (frameRows A)
  let D := geometricBase F k (frameRows A)
  have hc (a : k) : τ (algebraMap k M a) = algebraMap k M a :=
    τ.commutes (algebraMap L D (algebraMap k L a))
  have hb (b : M) (h : IsAlgebraic (cutBase F (algebraMap C₀ M ∘ v)) b) : τ b = b := by
    rw [← ha] at h
    exact τ.commutes (⟨b,subset_adjoin L {u : M | IsAlgebraic (cutBase F (frameRows A)) u} h⟩ : D)
  have he (a : E) : τ.toRingEquiv (algebraMap E M a) = algebraMap E M a :=
    recover_motion hg ht (u:=AlgEquiv.refl) (s:=AlgEquiv.refl)
      (fun _ => rfl) τ.toRingEquiv hc hb a
  exact ⟨AlgEquiv.ofRingEquiv he,hτ⟩

end Septic.CurveIndex
