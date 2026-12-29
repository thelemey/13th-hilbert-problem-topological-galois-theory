import Septic.HessianMoments

/-! Записки 47 и 49. Старший коэффициент бинарного гессиана
и исключение корня на бесконечности для независимых меток. -/
namespace Septic
open Finset Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M}

set_option maxHeartbeats 600000 in
theorem hessian_leading (x : Label → M) :
    (hessian7 (sevenPolynomial x)).coeff 10 =
      (∑ i, x i)^2 - 7*(∑ i, x i^2) := by
  let P := sevenPolynomial x
  have hz (n : ℕ) (hn : 7 < n) : P.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [show P.natDegree = 7 from seven_degree _]; exact hn)
  have hc : (hessian7 P).coeff 10 = 14*P.coeff 5 - 6*(P.coeff 6)^2 := by
    rw [hessian7,mul_assoc,coeff_sub,← map_ofNat C 7,← map_ofNat C 6,coeff_C_mul,
      coeff_C_mul,sq,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ,coeff_derivative,hz 8 (by decide),hz 9 (by decide),
      hz 10 (by decide),hz 11 (by decide),hz 12 (by decide),show P.coeff 7 = 1 from seven_leading x]
    ring
  obtain ⟨_,h₁,h₂,_⟩ := newton_three univ x
  rw [coeff_reverse,seven_degree,revAt_le (by decide : 1 ≤ 7)] at h₁
  rw [coeff_reverse,seven_degree,revAt_le (by decide : 2 ≤ 7)] at h₂
  change P.coeff 6 = _ at h₁
  change 2*P.coeff 5 = _ at h₂
  rw [hc,h₁]
  linear_combination 7*h₂

theorem independent_leading [CharZero M] (hi : AlgebraicIndependent k x) :
    (hessian7 (sevenPolynomial x)).coeff 10 ≠ 0 := by
  rw [hessian_leading]
  intro he
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  have hh (j : Label) : (∑ i, x i) = 7*x j := by
    have hu := congrArg (d j) (sub_eq_zero.mp he)
    rw [show (7:M)*(∑ i, x i^2) = (7:ℕ) • (∑ i, x i^2) by
      simp only [nsmul_eq_mul,Nat.cast_ofNat],map_nsmul] at hu
    simp [map_sum,Derivation.leibniz_pow,hd,nsmul_eq_mul,smul_eq_mul] at hu
    linear_combination hu / 2
  exact (by decide : (0:Label) ≠ 1) (hi.injective
    (mul_left_cancel₀ (show (7:M) ≠ 0 by norm_num) ((hh 0).symm.trans (hh 1))))

end Septic
