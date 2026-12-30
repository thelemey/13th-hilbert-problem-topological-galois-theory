import Septic.CurveIndexSurfaceFrameDominance
import Septic.MotionsMatrixBase

/-! Записка 04. §7. Идеал соотношений над исходным полем констант. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}
variable {C₀ : Type} [Field C₀] [Algebra F C₀] [Algebra C₀ M] [IsScalarTower F C₀ M]
    {v : Fin 3 × FrameSlot → C₀}

omit [Algebra F k] [IsScalarTower F k M] in
theorem independent_over_constants {I : Type} {y : I → M}
    (ht : IsTranscendenceBasis F v)
    (hi : AlgebraicIndependent (cutBase F (algebraMap C₀ M ∘ v)) y) :
    AlgebraicIndependent C₀ y := by
  let D := cutBase F (algebraMap C₀ M ∘ v)
  obtain ⟨r,hr⟩ := cutBase_inside (M:=M) F v
  letI : Algebra D C₀ := r.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=D) (S:=C₀) (A:=M) fun b => (hr b).symm
  letI : Algebra.IsAlgebraic D C₀ := ⟨fun a => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom D C₀ M) (algebraMap C₀ M).injective]
    exact cutBase_algebraic ht a⟩
  exact hi.extendScalars C₀

theorem root_cone [CharZero M] [IsAlgClosed C₀]
    (ht : IsTranscendenceBasis F v) (ha : frameRows A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hq : AlgebraicIndependent F q)
    (hx : x ∈ coneSolutions 4 (frameForms V q) (frameRows A) (.inl none)) :
    Algebra.trdeg C₀ (adjoin C₀ (Set.range x)) = 3 ∧
      RingHom.ker (aeval x : RootRing C₀ 7 →ₐ[C₀] M) = coneIdeal C₀ 4 3 := by
  obtain ⟨t,hh⟩ := frame_dominance (frame_independent hi) hq hx
  rw [ha] at hh
  have he := cone_dominant (r:=3) (m:=4) hx.2.2 (independent_over_constants ht hh)
  letI : CharZero C₀ := RingHom.charZero (algebraMap C₀ M)
  exact ⟨by simpa using he,cone_generic (surface_prime C₀) hx.2.2 he.ge⟩

end Septic.CurveIndex
