import Septic.QuarticMotionUnbranched
import Septic.QuarticMotionDegreeEverywhere

/-! Записка 62. §9. Число листов нормализации, вычисленное по полю дробей. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R L M : Type} [CommRing R] [IsDomain R]
    [Field L] [Field M] [Field Ω] [Algebra R L] [IsFractionRing R L]
    [Algebra R M] [Algebra L M] [IsScalarTower R L M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M]

theorem Unbranched.degree [Algebra ℂ R] {a : R →ₐ[ℂ] boundedAlgebra}
    (h : Unbranched a.toRingHom M) (hi : Injective a) (z : punctured) :
    Module.finrank L M ≤ Nat.card {y : LiftedPoint a.toRingHom M // y.base = z} := by
  refine degree_everywhere (L:=L) (b:=LiftedPoint.value) a hi h.cover.1 h.cover.2 ?_ z
  exact fun w q hq => ⟨⟨w,q,hq⟩,rfl,rfl⟩

end Septic.QuarticMotion
