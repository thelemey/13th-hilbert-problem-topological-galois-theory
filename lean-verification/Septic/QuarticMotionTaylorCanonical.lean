import Septic.QuarticMotionCoefficientSupport
import Septic.QuarticMotionTaylorPower
import Septic.QuarticMotionTaylorVariable

/-! Записка 62. §9. Коэффициенты постоянны, выбор точки при вычислении ряда несущественен. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
variable {m : ℕ}

theorem polyCoeff_constant (d : TriIndex) (F : boundedAlgebra) (z z' : punctured) :
    atPoint z (polyCoeff d F) = atPoint z' (polyCoeff d F) := by
  have h : DependsOn (insert 0 (insert 1 (insert 2 ∅))) F := by
    intro x y he
    have e : x = y := by
      apply Subtype.ext
      funext i
      exact he i (by fin_cases i <;> simp)
    rw [e]
  exact (((h.coefficient (d 0)).coefficient (d 1)).coefficient (d 2)) z z' (by simp)

theorem taylor_independent (z z' : punctured) (F : boundedAlgebra) :
    taylorMap z F = taylorMap z' F := by
  apply MvPowerSeries.ext
  intro d
  exact polyCoeff_constant d F z z'

theorem taylor_substitution (hm : 0 < m) (z : punctured) (F : boundedAlgebra) :
    taylorMap z (powerPull hm F) = powerMap ℂ hm (taylorMap z F) := by
  rw [taylor_power,taylor_independent (diskPower hm z) z]

theorem taylor_exists :
    ∃ T : boundedAlgebra →ₐ[ℂ] MvPowerSeries (Fin 3) ℂ,
      (∀ i, T (axisX i) = MvPowerSeries.X i) ∧
      ∀ (m : ℕ) (hm : 0 < m) (F : boundedAlgebra),
        T (powerPull hm F) = powerMap ℂ hm (T F) := by
  obtain ⟨a,ha⟩ := log_nonempty
  exact ⟨taylorMap (expThree ⟨a,ha⟩),taylor_variable _,fun _ hm => taylor_substitution hm _⟩

end Septic.QuarticMotion
