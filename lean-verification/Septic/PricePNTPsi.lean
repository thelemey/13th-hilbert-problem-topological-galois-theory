import Septic.PricePNTLcm
import Septic.CostLogBounds

/-! Записка 58. §3. Сравнение с делителем записки 60 и явная линейная оценка. -/
namespace Septic.Price
open Finset
open scoped Nat ArithmeticFunction.vonMangoldt
namespace Counting
variable {n p k : ℕ}

open Cost Real

theorem lcm_valuation (n : ℕ) (hp : p.Prime) :
    (L n).factorization p ≤ 1 + ((n/p)!).factorization p := by
  cases h : (L n).factorization p with
  | zero => omega
  | succ a =>
    have hd := (hp.pow_dvd_iff_le_factorization (lcm_pos n).ne').mpr h.ge
    have he := prime_power_le hp (Nat.succ_pos a) hd
    rw [pow_succ] at he
    have hf := Nat.dvd_factorial (pow_pos hp.pos a) ((Nat.le_div_iff_mul_le hp.pos).mpr he)
    have hc := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hf
    omega

theorem divisor_dvd (n : ℕ) : divisor n 1 ∣ n ! / L n := by
  apply combine
  intro p hp
  have hn := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) (lcm_factorial n)) (lcm_pos n)
  rw [hp.pow_dvd_iff_le_factorization hn.ne',Nat.factorization_div (lcm_factorial n)]
  change n / p - 1 ≤ (n !).factorization p - (L n).factorization p
  rw [legendre_step hp]
  have := lcm_valuation n hp
  omega

theorem psi_upper (n : ℕ) : psi n ≤ (2 + log 4) * n := by
  have hd := Nat.mul_dvd_mul (divisor_dvd n) (dvd_refl (L n))
  rw [Nat.div_mul_cancel (lcm_factorial n)] at hd
  have he := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos (divisor_pos n 1) (lcm_pos n)))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos n) hd))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (divisor_pos n 1).ne')
    (Nat.cast_ne_zero.mpr (lcm_pos n).ne')] at he
  have hg := gap_explicit n 1
  rw [Nat.cast_one,one_mul] at hg
  rw [psi_log]
  linarith

end Counting

end Septic.Price
