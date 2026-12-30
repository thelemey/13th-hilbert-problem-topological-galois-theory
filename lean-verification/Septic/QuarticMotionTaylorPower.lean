import Septic.QuarticMotionPowerRemainder
import Septic.QuarticMotionTaylorHom
import Septic.QuarticMotionPowerCoefficients

/-! Записка 62. §9. Совместимость с заменой всех координат на m-е степени. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
variable {m : ℕ}

theorem polyCoeff_pull (hm : 0 < m) (d : TriIndex) (F : boundedAlgebra) :
    polyCoeff (m • d) (powerPull hm F) = powerPull hm (polyCoeff d F) := by
  simp only [polyCoeff_apply,Finsupp.smul_apply,smul_eq_mul,axisCoeff_pull]

theorem polyCoeff_skip (hm : 0 < m) (d : TriIndex) (h : ∀ e : TriIndex, d ≠ m • e)
    (F : boundedAlgebra) : polyCoeff d (powerPull hm F) = 0 := by
  rw [polyCoeff_apply]
  by_cases h0 : m ∣ d 0
  · obtain ⟨a,ha⟩ := h0
    rw [ha,axisCoeff_pull]
    by_cases h1 : m ∣ d 1
    · obtain ⟨b,hb⟩ := h1
      rw [hb,axisCoeff_pull]
      apply axisCoeff_skip hm
      rintro ⟨c,hc⟩
      apply h (triIndex a b c)
      ext i
      rw [Finsupp.smul_apply,smul_eq_mul,triIndex_apply]
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    rw [axisCoeff_skip hm _ h1,axisCoeff_zero]
  rw [axisCoeff_skip hm _ h0,axisCoeff_zero,axisCoeff_zero]

theorem taylor_power (hm : 0 < m) (z : punctured) (F : boundedAlgebra) :
    taylorMap z (powerPull hm F) = powerMap ℂ hm (taylorMap (diskPower hm z) F) := by
  apply MvPowerSeries.ext
  intro d
  by_cases he : ∃ e : TriIndex, d = m • e
  · obtain ⟨e,rfl⟩ := he
    rw [power_coeff,taylor_coeff,taylor_coeff,polyCoeff_pull,point_power]
  have h : ∀ e : TriIndex, d ≠ m • e := not_exists.mp he
  rw [power_other hm _ h,taylor_coeff,polyCoeff_skip hm _ h,map_zero]

end Septic.QuarticMotion
