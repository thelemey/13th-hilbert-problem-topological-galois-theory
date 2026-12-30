import Septic.QuarticMotionSeriesValue
import Septic.QuarticMotionOrderExact

/-! Записка 62. §9. Вложение базового поля с заданной картой на регулярных функциях. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem FirstOrderChart.embedding [IsDomain R] [IsNoetherianRing R]
    (h : FirstOrderChart e τ l) (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] :
    ∃ ι : L →+* LocalFrac k, ∀ r : R, ι (algebraMap R L r) = intoLocal k (τ r) := by
  let ψ := (intoLocal k).comp τ.toRingHom
  have hi : Function.Injective ψ :=
    (IsFractionRing.injective _ _).comp h.injective
  exact ⟨IsFractionRing.lift hi,fun r => IsFractionRing.lift_algebraMap hi r⟩

end Septic.QuarticMotion
