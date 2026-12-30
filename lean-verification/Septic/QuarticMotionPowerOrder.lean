import Septic.QuarticMotionPowerCoefficients
import Mathlib.RingTheory.MvPowerSeries.Order

/-! Записка 62. §9. Точное умножение порядка на показатель одновременной степенной замены. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {m : ℕ} {d e : Fin 3 →₀ ℕ} {f g : MvPowerSeries (Fin 3) k}

theorem power_degree (m : ℕ) (d : Fin 3 →₀ ℕ) : (m • d).degree = m * d.degree := by
  rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,mul_sum]
  simp only [Finsupp.smul_apply,smul_eq_mul]

theorem power_order (hm : 0 < m) (f : MvPowerSeries (Fin 3) k) :
    (powerMap k hm f).order = (m : ℕ∞) * f.order := by
  apply le_antisymm
  · by_cases hf : f = 0
    · rw [hf,map_zero,order_zero,ENat.mul_top (Nat.cast_ne_zero.mpr hm.ne')]
    obtain ⟨d,hd,he⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.mp hf)
    have hn : coeff (m • d) (powerMap k hm f) ≠ 0 := by rwa [power_coeff]
    apply (order_le hn).trans
    rw [power_degree,Nat.cast_mul,he]
  apply le_order
  intro e he
  by_cases h : ∃ d : Fin 3 →₀ ℕ, e = m • d
  · obtain ⟨d,rfl⟩ := h
    rw [power_coeff]
    apply coeff_of_lt_order
    rw [power_degree,Nat.cast_mul] at he
    exact lt_of_not_ge fun hn => he.not_ge (mul_le_mul_of_nonneg_left hn (zero_le _))
  exact power_other hm f (not_exists.mp h)

theorem power_compare (hm : 0 < m) (f g : MvPowerSeries (Fin 3) k) :
    (powerMap k hm f).order ≤ (powerMap k hm g).order ↔ f.order ≤ g.order := by
  rw [power_order,power_order]
  exact ENat.mul_le_mul_left_iff (Nat.cast_ne_zero.mpr hm.ne') (ENat.coe_ne_top _)

end Septic.QuarticMotion
