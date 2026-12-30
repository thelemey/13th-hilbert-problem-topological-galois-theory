import Mathlib.RingTheory.Ideal.Maps
import Septic.QuarticMotionSeriesLayer

/-! Записка 62. §9. Линейное условие на карту формальных координат в точке. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

theorem piece_zero_degree (f : MvPowerSeries (Fin 3) k) :
    piece 0 f = MvPolynomial.C (constantCoeff f) := by
  apply MvPolynomial.coe_injective (Fin 3) k
  rw [piece_coe,MvPolynomial.coe_C]
  ext d
  rw [coeff_homogeneousComponent,coeff_C]
  simp only [Finsupp.degree_eq_zero_iff]
  split
  · subst d
    rfl
  rfl

theorem positive_order_of_zero {f : MvPowerSeries (Fin 3) k} (h : constantCoeff f = 0) :
    (1 : ℕ∞) ≤ f.order := by
  apply le_order
  intro d hd
  have hh : d.degree < 1 := by exact_mod_cast hd
  have he := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh))
  subst d
  exact h

structure FirstOrderChart (e : R →ₐ[k] k) (τ : R →ₐ[k] MvPowerSeries (Fin 3) k)
    (l : MvPolynomial (Fin 3) k →ₐ[k] R) : Prop where
  center : ∀ a, constantCoeff (τ a) = e a
  inverse : ∀ a ∈ RingHom.ker e, a - l (piece 1 (τ a)) ∈ RingHom.ker e ^ 2

end Septic.QuarticMotion
