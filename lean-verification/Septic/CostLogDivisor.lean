import Septic.CostLegendre
import Mathlib.NumberTheory.Primorial

/-! Записка 60. §4. Разложение логарифмов и две стороны разности между логарифмами факториала и D(n,d). -/
namespace Septic.Cost
open Finset
open scoped Nat
variable {n p d : ℕ}

open Real

theorem log_product (n : ℕ) (f : ℕ → ℕ) :
    log ((∏ p ∈ primes n, p ^ f p : ℕ) : ℝ) = ∑ p ∈ primes n, (f p:ℝ) * log p := by
  rw [Nat.cast_prod,log_prod]
  · simp only [Nat.cast_pow,log_pow]
  intro p hp
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (mem_primes.mp hp).2.ne_zero)

theorem chebyshev (n : ℕ) : ∑ p ∈ primes n, log p ≤ n * log 4 := by
  have hh := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (primorial_pos n))
    (Nat.cast_le.mpr (primorial_le_4_pow n))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hh
  apply le_trans _ hh
  change _ ≤ log ((∏ p ∈ primes n, p : ℕ) : ℝ)
  rw [Nat.cast_prod,log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (mem_primes.mp hp).2.ne_zero

theorem log_gap (n d : ℕ) :
    0 ≤ log (n ! : ℝ) - log (divisor n d) ∧
    log (n ! : ℝ) - log (divisor n d) ≤
      n * (∑ p ∈ primes n, log p / ((p:ℝ)*(p-1))) + d * ∑ p ∈ primes n, log p := by
  have he : log (n ! : ℝ) = ∑ p ∈ primes n, (((n !).factorization p):ℝ) * log p := by
    conv_lhs => rw [factorial_product n]
    exact log_product n _
  have hn (p) (hp : p ∈ primes n) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (mem_primes.mp hp).2.one_le)
  rw [he,divisor,log_product,← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun p hp => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (legendre_gap (mem_primes.mp hp).2 n d).1) (hn p hp))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [← sub_mul]
  refine (mul_le_mul_of_nonneg_right (legendre_gap (mem_primes.mp hp).2 n d).2 (hn p hp)).trans ?_
  exact le_of_eq (by ring)

end Septic.Cost
