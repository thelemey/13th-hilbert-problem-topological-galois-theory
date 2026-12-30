import Septic.QuarticMotionUnbranchedDegree
import Septic.QuarticMotionUnbranchedValues
import Septic.QuarticMotionNormalizationSplit

/-! Записка 62. §9. Получение локальных данных нормализации из неветвления и первого порядка. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] {A : Subalgebra ℂ M} {L : IntermediateField ℂ M}
    {e : A →ₐ[ℂ] ℂ}

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1100000 in
theorem Unbranched.assemble [FiniteDimensional L M] [IsNoetherianRing A]
    {α : A →ₐ[ℂ] boundedAlgebra} {l : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A}
    (h : Unbranched α.toRingHom M)
    (hc : ∀ w, FirstOrderChart e ((taylorMap w).comp α) l)
    (ha : ∀ a : A, (a : M) ∈ L)
    (hf : ∀ x : L, ∃ a b : A, (x : M) = (a : M) / (b : M)) :
    Nonempty (NormalizationChart L e) := by
  letI : Algebra A L := (toMarked ha).toAlgebra
  haveI : IsFractionRing A L := (marked_fractions ha hf).1
  haveI : IsScalarTower A L M := (marked_fractions ha hf).2
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨u,hu⟩ := log_nonempty
  let w := expThree ⟨u,hu⟩
  have hi : Function.Injective α := fun _ _ he =>
    (hc w).injective (congrArg (taylorMap w) he)
  exact ⟨{
    Y := LiftedPoint α.toRingHom M
    topology := inferInstance
    p := LiftedPoint.base
    cover := h.cover.1
    finite := h.cover.2
    degree := h.degree (L:=L) hi
    base := α
    back := l
    first := hc
    values := LiftedPoint.value
    above := fun y => y.over
    separates := fun _ _ => LiftedPoint.separate
    regular := h.regular }⟩

end Septic.QuarticMotion
