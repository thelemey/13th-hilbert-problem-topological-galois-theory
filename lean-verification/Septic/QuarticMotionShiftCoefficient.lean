import Septic.QuarticMotionSliceCoefficient

/-! Записка 62. §9. Сдвиг индексов при умножении на степень координаты. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem axisCoeff_shift (i : Fin 3) (r m : ℕ) (F : boundedAlgebra) :
    axisCoeff i (r + m) (axisX i ^ m * F) = axisCoeff i r F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,axisCoeff,delta_coordinate,ih]

theorem axisCoeff_below (i : Fin 3) {r m : ℕ} (h : r < m) (F : boundedAlgebra) :
    axisCoeff i r (axisX i ^ m * F) = 0 := by
  induction r generalizing m with
  | zero =>
    rw [axisCoeff,map_mul,map_pow,trace_same,zero_pow h.ne',zero_mul]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ',mul_assoc,axisCoeff,delta_coordinate]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem axisCoeff_variable (i : Fin 3) (n : ℕ) :
    axisCoeff i n (axisX i) = if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp [axisCoeff,trace_same]
  | succ n =>
    have h := axisCoeff_shift i n 1 1
    rw [pow_one,mul_one,axisCoeff_fixed (map_one (axisTrace i))] at h
    simpa using h

end Septic.QuarticMotion
