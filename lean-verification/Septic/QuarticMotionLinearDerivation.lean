import Septic.QuarticMotionSeriesPoint
import Septic.QuarticMotionCotangent
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Записка 62. §9. Коэффициенты линейной части определяют касательные векторы в центре. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem first_product (i : Fin 3) (f g : MvPowerSeries (Fin 3) k) :
    coeff (Finsupp.single i 1) (f*g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      constantCoeff g * coeff (Finsupp.single i 1) f := by
  rw [coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map,Finset.Nat.sum_antidiagonal_succ]
  simp [mul_comm]

noncomputable def axisTangent (τ : R →ₐ[k] MvPowerSeries (Fin 3) k) (i : Fin 3) :
    R →ₗ[k] k :=
  (coeff (Finsupp.single i 1)).comp τ.toLinearMap

theorem axisTangent_at (hc : ∀ a, constantCoeff (τ a) = e a) (i : Fin 3) :
    AtPoint e (axisTangent τ i) := by
  intro a b
  simp only [axisTangent,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,
    first_product,hc]

noncomputable def tangentImage (τ : R →ₐ[k] MvPowerSeries (Fin 3) k) :
    (Fin 3 → k) →ₗ[k] (R →ₗ[k] k) where
  toFun v := ∑ i, v i • axisTangent τ i
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,mul_smul]

theorem tangentImage_apply (v : Fin 3 → k) (a : R) :
    tangentImage τ v a = ∑ i, v i * coeff (Finsupp.single i 1) (τ a) := by
  simp [tangentImage,LinearMap.sum_apply,axisTangent]

theorem tangentImage_at (hc : ∀ a, constantCoeff (τ a) = e a) (v : Fin 3 → k) :
    AtPoint e (tangentImage τ v) := by
  intro a b
  rw [tangentImage_apply,tangentImage_apply,tangentImage_apply,map_mul]
  simp only [first_product,hc,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Septic.QuarticMotion
