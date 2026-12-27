import Septic.CurveWitness
import Septic.Stage

/-! Независимость заданного элемента сохраняется при вложении
текущего поля в следующий этап. Для точного действия достаточно
одного нового элемента, алгебраического над прежним полем кривой. -/
namespace Septic.Curve
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E F : IntermediateField k Ω} (M : IntermediateField F Ω) [IsGalois F M]

theorem external_inside (π : A7 ≃* (M ≃ₐ[F] M)) (le : E ≤ F)
    (C : IntermediateField k E) (hd : Algebra.trdeg k C = 1)
    {h : E} (hh : Transcendental C h)
    {x : Ω} (hx : x ∈ M) (hn : x ∉ F) (ha : IsAlgebraic C x) :
    ExternalCurve k π (inclusion le h) := by
  have hl : lift C ≤ F := (lift_le C).trans le
  let D := restrict hl
  have he (y : Ω) : IsAlgebraic D y ↔ IsAlgebraic C y := by
    rw [← algebraic_lift D,← algebraic_lift C]
    unfold D
    rw [lift_restrict]
  have ht : Transcendental D (inclusion le h) := by
    apply (transcendental_algebraMap_iff (algebraMap F Ω).injective).mp
    intro hy
    exact (transcendental_algebraMap_iff (algebraMap E Ω).injective).mpr hh ((he _).mp hy)
  have hd' : Algebra.trdeg k D = 1 := by
    rw [← (restrict_algEquiv hl).trdeg_eq,← (liftAlgEquiv C).trdeg_eq,hd]
  apply external_of_new π hd' ht
  let z : M := ⟨x,hx⟩
  refine ⟨z,?_,?_⟩
  · intro hm
    obtain ⟨u,hu⟩ := mem_bot.mp hm
    exact hn ((show (u : Ω) = x from congrArg Subtype.val hu) ▸ u.property)
  · exact (isAlgebraic_algebraMap_iff (algebraMap M Ω).injective).mp ((he x).mpr ha)

end Septic.Curve
