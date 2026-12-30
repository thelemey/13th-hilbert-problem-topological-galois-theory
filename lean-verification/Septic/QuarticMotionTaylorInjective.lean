import Septic.QuarticMotionTaylorCanonical
import Septic.QuarticMotionSliceUnique

/-! Записка 62. §9. Вложение алгебры функций в формальное кольцо. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem taylor_zero (h : taylorMap z F = 0) : F = 0 := by
  apply slice_unique (i:=0)
  intro a
  apply slice_unique (i:=1)
  intro b
  apply slice_unique (i:=2)
  intro c
  apply bounded_ext
  intro w
  have hh := congrArg (MvPowerSeries.coeff (triIndex a b c)) h
  rw [taylor_coeff,polyCoeff_constant _ _ z w,map_zero,polyCoeff_apply,
    triIndex_apply,triIndex_apply,triIndex_apply] at hh
  exact hh

theorem taylor_injective (z : punctured) : Injective (taylorMap z) := by
  intro F G he
  exact sub_eq_zero.mp (taylor_zero (z:=z) (F:=F-G) (by rw [map_sub,he,sub_self]))

theorem taylor_embedding :
    ∃ T : boundedAlgebra →ₐ[ℂ] MvPowerSeries (Fin 3) ℂ, Injective T ∧
      (∀ i, T (axisX i) = MvPowerSeries.X i) ∧
      ∀ (m : ℕ) (hm : 0 < m) (F : boundedAlgebra),
        T (powerPull hm F) = powerMap ℂ hm (T F) := by
  obtain ⟨a,ha⟩ := log_nonempty
  exact ⟨taylorMap (expThree ⟨a,ha⟩),taylor_injective _,taylor_variable _,
    fun _ hm => taylor_substitution hm _⟩

end Septic.QuarticMotion
