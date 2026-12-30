import Septic.CostLogDivisor
import Septic.CostLogTail

/-! Записка 60. §4. Явная линейная погрешность в логарифмах. Нижняя оценка факториала без асимптотической формулы. -/
namespace Septic.Cost
open Finset
open scoped Nat
variable {n p d : ℕ}

open Real

theorem factorial_lower (n : ℕ) : (n:ℝ) * log n - n ≤ log (n ! : ℝ) := by
  by_cases hn : n = 0
  · subst n;simp
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ht : (0:ℝ) < n ! := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hh := log_le_log (div_pos (pow_pos hp n) ht) (pow_div_factorial_le_exp n hp.le n)
  rw [log_div (pow_pos hp n).ne' ht.ne',log_pow,log_exp] at hh
  linarith

theorem factorial_upper_log (n : ℕ) : log (n ! : ℝ) ≤ (n:ℝ) * log n := by
  have hh := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  rwa [Nat.cast_pow,log_pow] at hh

theorem gap_explicit (n d : ℕ) :
    log (n ! : ℝ) - log (divisor n d) ≤ (2 + d * log 4) * n := by
  apply (log_gap n d).2.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (prime_tail n) (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_left (chebyshev n) (Nat.cast_nonneg d))).trans ?_
  exact le_of_eq (by ring)

theorem log_lower (n d : ℕ) :
    (n:ℝ) * log n - (3 + d * log 4) * n ≤ log (divisor n d) := by
  linarith [gap_explicit n d,factorial_lower n]

theorem log_bounds {a : ℕ} (ha : 0 < a) (hl : divisor n d ∣ a) (hu : a ≤ n !) :
    |log (a:ℝ) - n * log n| ≤ (3 + d * log 4) * n := by
  have he := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (divisor_pos n d))
    (Nat.cast_le.mpr (Nat.le_of_dvd ha hl))
  have hh := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr ha) (Nat.cast_le.mpr hu)
  have ht := hh.trans (factorial_upper_log n)
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith [log_lower n d]

end Septic.Cost
