import Septic.SeriesHensel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Ветви X^(m+2) - X² + s² = 0 в окрестности s = 0.
Простые ветви выходят из корней единицы. Ветвь с начальным
членом s строим подстановкой X = s/v в моническое уравнение для v. -/
namespace Septic.Curve
open Polynomial
open scoped PowerSeries

variable {k : Type} [Field k] [CharZero k] {m : ℕ}

omit [CharZero k] in
theorem trinomial_monic {R : Type} [CommRing R] [Nontrivial R]
    {j n : ℕ} (hj : j < n) (t : R) :
    (X^n - (X^j - C t)).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_sub_le _ _)
  rw [degree_X_pow]
  exact max_lt (by exact_mod_cast hj) (lt_of_le_of_lt degree_C_le
    (by exact_mod_cast (show 0 < n by omega)))

theorem unramified (hm : 0 < m) (a : k) (ha : a^m = 1) :
    ∃ b : k⟦X⟧, b^(m+2) - b^2 + PowerSeries.X^2 = 0 ∧ PowerSeries.constantCoeff b = a := by
  have hn : a ≠ 0 := by intro hz; simp [hz,zero_pow hm.ne'] at ha
  let P : Polynomial k⟦X⟧ := X^(m+2) - (X^2 - C (PowerSeries.X^2))
  have h : PowerSeries.constantCoeff (P.eval (PowerSeries.C a)) = 0 := by
    simp [P,pow_add,ha]
  have hd : IsUnit (PowerSeries.constantCoeff (P.derivative.eval (PowerSeries.C a))) := by
    simp only [P,map_sub,derivative_X_pow,derivative_C,sub_zero]
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    simp only [map_sub,map_mul,map_natCast,map_pow,PowerSeries.constantCoeff_C]
    rw [show m+2-1 = m+1 by omega,pow_succ,ha]
    convert isUnit_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn) using 1
    push_cast
    ring
  obtain ⟨b,hb,hb'⟩ := series_lift P (trinomial_monic (by omega) _) a h hd
  refine ⟨b,?_,hb'⟩
  simpa [P,sub_sub_eq_add_sub,sub_add_eq_add_sub] using hb

theorem inverse_branch (k : Type) [Field k] [CharZero k] (hm : 0 < m) :
    ∃ v : k⟦X⟧, v^(m+2) - v^m + PowerSeries.X^m = 0 ∧ PowerSeries.constantCoeff v = 1 := by
  let P : Polynomial k⟦X⟧ := X^(m+2) - (X^m - C (PowerSeries.X^m))
  have h : PowerSeries.constantCoeff (P.eval (PowerSeries.C 1)) = 0 := by
    simp [P,zero_pow hm.ne']
  have hd : IsUnit (PowerSeries.constantCoeff (P.derivative.eval (PowerSeries.C 1))) := by
    simp only [P,map_sub,derivative_X_pow,derivative_C,sub_zero]
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    simp only [map_sub,map_mul,map_natCast,map_pow,PowerSeries.constantCoeff_C]
    norm_num
  obtain ⟨b,hb,hb'⟩ := series_lift P (trinomial_monic (by omega) _) 1 h hd
  refine ⟨b,?_,hb'⟩
  simpa [P,sub_sub_eq_add_sub,sub_add_eq_add_sub] using hb

end Septic.Curve
