import Septic.QuarticMotionAnalyticSplitting
import Septic.QuarticMotionAdjoinFractions
import Septic.QuarticMotionChartEmbedding

/-! Записка 62. §9. Данные локальной карты нормализации над произведением проколотых дисков. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {M : Type} [Field M] [Algebra ℂ M] {A : Subalgebra ℂ M} {L : IntermediateField ℂ M}
    {e : A →ₐ[ℂ] ℂ}

structure NormalizationChart (L : IntermediateField ℂ M) (e : A →ₐ[ℂ] ℂ) where
  Y : Type
  [topology : TopologicalSpace Y]
  p : Y → punctured
  cover : IsCoveringMap p
  finite : ∀ z, Finite {y : Y // p y = z}
  degree : ∀ z, Module.finrank L M ≤ Nat.card {y : Y // p y = z}
  base : A →ₐ[ℂ] boundedAlgebra
  back : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A
  first : ∀ z, FirstOrderChart e ((taylorMap z).comp base) back
  values : Y → integralClosure A M →+* ℂ
  above : Above p base.toRingHom values
  separates : ∀ y y', p y = p y' → (∀ x, values y x = values y' x) → y = y'
  regular : ∀ x, LocalExpression p (fun y => values y x)

end Septic.QuarticMotion
