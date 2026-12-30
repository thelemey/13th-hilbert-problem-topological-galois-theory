import Septic.QuarticMotionWholePrimitive
import Septic.QuarticMotionSeparateValues
import Septic.QuarticMotionIntegralPoint

/-! Записка 62. §9. Все вложения специализируются в различные точки нормализации вне одного нуля. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R L M Ω : Type} [CommRing R] [IsDomain R]
    [Field L] [Field M] [Field Ω] [Algebra R L] [IsFractionRing R L]
    [Algebra R M] [Algebra L M] [IsScalarTower R L M]
    [Algebra R Ω] [Algebra L Ω] [IsScalarTower R L Ω]
    [FiniteDimensional L M] [Algebra.IsSeparable L M] [IsAlgClosed Ω]

theorem whole_specializations {k : Type} [Field k] [IsAlgClosed k] :
    ∃ r : R, r ≠ 0 ∧ ∀ g : R →+* k, Surjective g → g r ≠ 0 →
      ∃ f : (M →ₐ[L] Ω) → integralClosure R M →+* k,
        Injective f ∧ ∀ φ a, f φ (algebraMap R (integralClosure R M) a) = g a := by
  obtain ⟨x,hx⟩ := whole_primitive (R:=R) (M:=M) (L:=L) (Ω:=Ω)
  let u := fun φ : M →ₐ[L] Ω => wholeMap R φ x
  have hu : Injective u := fun _ _ he => hx (congrArg Subtype.val he)
  obtain ⟨r,hr,hd⟩ := separate_values (R:=R) hu
  refine ⟨r,hr,fun g hg hgr => ?_⟩
  have hi : Injective (algebraMap R (integralClosure R Ω)) := by
    intro a b he
    have hh : algebraMap R Ω a = algebraMap R Ω b := congrArg Subtype.val he
    rw [IsScalarTower.algebraMap_apply R L Ω,IsScalarTower.algebraMap_apply R L Ω,
      (algebraMap L Ω).injective.eq_iff,(IsFractionRing.injective R L).eq_iff] at hh
    exact hh
  obtain ⟨h,hc⟩ := integral_point hi g hg
  have hh := hd k h (by rw [hc];exact hgr)
  refine ⟨fun φ => h.comp (wholeMap R φ).toRingHom,?_,fun φ a => ?_⟩
  · intro φ ψ he
    exact hh (DFunLike.congr_fun he x)
  change h ((wholeMap R φ) (algebraMap R (integralClosure R M) a)) = _
  rw [AlgHom.commutes,hc]

end Septic.QuarticMotion
