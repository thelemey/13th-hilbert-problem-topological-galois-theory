import Septic.QuarticMotionFiberCard
import Septic.QuarticMotionWholeDegree
import Septic.QuarticMotionBoundedAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Записка 62. §9. Нижняя оценка числа листов над каждой точкой из полноты нормализации. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R L M : Type} [CommRing R] [IsDomain R]
    [Field L] [Field M] [Field Ω] [Algebra R L] [IsFractionRing R L]
    [Algebra R M] [Algebra L M] [IsScalarTower R L M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M]
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured} {b : Y → integralClosure R M →+* ℂ}

theorem degree_everywhere [Algebra ℂ R] (α : R →ₐ[ℂ] boundedAlgebra) (ha : Injective α)
    (hp : IsCoveringMap p) (hfin : ∀ z, Finite {y : Y // p y = z})
    (hall : ∀ z, ∀ q : integralClosure R M →+* ℂ,
      PointOver ((atPoint z).comp α).toRingHom q → ∃ y, p y = z ∧ b y = q) (w : punctured) :
    Module.finrank L M ≤ Nat.card {y : Y // p y = w} := by
  obtain ⟨r,hr,h⟩ := whole_degree (R:=R) (M:=M) (L:=L) (k:=ℂ)
  have he : ∃ z, atPoint z (α r) ≠ 0 := by
    by_contra! hz
    exact hr (ha ((bounded_ext hz).trans (map_zero α).symm))
  obtain ⟨z,hz⟩ := he
  let g := (atPoint z).comp α
  have hg : Surjective g.toRingHom := fun c =>
    ⟨algebraMap ℂ R c,(g.commutes c).trans rfl⟩
  let I := {y : Y // p y = z}
  letI : Finite I := hfin z
  rw [fiber_card_eq hp w z]
  apply h g.toRingHom hg hz I (fun i => b i.val)
  intro q hq
  obtain ⟨y,hy,heq⟩ := hall z q hq
  exact ⟨⟨y,hy⟩,heq⟩

end Septic.QuarticMotion
