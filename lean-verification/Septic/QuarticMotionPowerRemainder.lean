import Septic.QuarticMotionShiftCoefficient
import Septic.QuarticMotionTracePower

/-! Записка 62. §9. Коэффициенты степенной замены по одной переменной через частное и остаток. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}
variable {m : ℕ}

theorem axisCoeff_remainder (hm : 0 < m) (i : Fin 3) (n r : ℕ) (hr : r < m)
    (F : boundedAlgebra) : axisCoeff i (m*n + r) (powerPull hm F) =
      if r = 0 then powerPull hm (axisCoeff i n F) else 0 := by
  have fixed (F : boundedAlgebra) :
      axisTrace i (powerPull hm (axisTrace i F)) = powerPull hm (axisTrace i F) := by
    rw [trace_power,trace_idem]
  induction n generalizing F with
  | zero =>
    rw [mul_zero,zero_add,pull_expansion hm i,axisCoeff_add,axisCoeff_below i hr,
      add_zero,axisCoeff_fixed (fixed F),axisCoeff]
  | succ n ih =>
    have e : m * (n + 1) + r = m * n + r + m := by rw [Nat.mul_succ]; omega
    rw [e,pull_expansion hm i,axisCoeff_add,axisCoeff_fixed (fixed F),
      if_neg (by omega : m*n + r + m ≠ 0),zero_add,axisCoeff_shift,ih,axisCoeff]

theorem axisCoeff_pull (hm : 0 < m) (i : Fin 3) (n : ℕ) (F : boundedAlgebra) :
    axisCoeff i (m*n) (powerPull hm F) = powerPull hm (axisCoeff i n F) := by
  simpa only [add_zero,if_true] using axisCoeff_remainder hm i n 0 hm F

theorem axisCoeff_skip (hm : 0 < m) (i : Fin 3) {n : ℕ} (hn : ¬ m ∣ n)
    (F : boundedAlgebra) : axisCoeff i n (powerPull hm F) = 0 := by
  have e := axisCoeff_remainder hm i (n / m) (n % m) (Nat.mod_lt n hm) F
  rwa [Nat.div_add_mod,if_neg (mt Nat.dvd_of_mod_eq_zero hn)] at e

end Septic.QuarticMotion
