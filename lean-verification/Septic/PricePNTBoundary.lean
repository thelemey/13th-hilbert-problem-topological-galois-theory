import Septic.PricePNTLaplace
import Septic.PricePNTPsi
import Septic.PricePNTAux

/-! Записка 58. §3. Граничные значения преобразования ошибки функции Чебышёва. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Asymptotics
open scoped ArithmeticFunction.vonMangoldt

def D : ℝ := 2 + Real.log 4

theorem D_pos : 0 < D := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 4)
  unfold D
  linarith

theorem scaled_bound (t : ℝ) : |scaled psi t| ≤ D := by
  have ht := Real.exp_pos t
  unfold scaled
  rw [abs_of_nonneg (div_nonneg (psi_nonneg _) ht.le),div_le_iff₀ ht]
  exact (psi_upper _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht.le) D_pos.le)

def errorTerm (t : ℝ) := scaled psi t - 1

theorem measurable_error : Measurable errorTerm := (measurable_scaled psi).sub measurable_const

theorem error_bound (t : ℝ) : |errorTerm t| ≤ D + 1 := by
  exact (abs_sub _ _).trans (add_le_add (scaled_bound t) (le_of_eq abs_one))

theorem psi_bigO : psi =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1:ℝ)) := by
  apply IsBigO.of_bound D
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (psi_nonneg n),Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)]
  exact psi_upper n

theorem series_lap {s : ℂ} (hs : 0 < s.re) :
    series (s+1) = (s+1) * lap (scaled psi) s := by
  have ht : 1 < (s+1).re := by simpa using hs
  rw [series,← mellin_to_lap]
  have he := LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one ht
    psi_bigO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  simpa only [psi,Complex.ofReal_sum] using he

theorem error_lap {s : ℂ} (hs : 0 < s.re) : lap errorTerm s = boundary s := by
  have hv : s+1 ≠ 0 := by
    intro h
    have ht : 1 < (s+1).re := by simpa using hs
    rw [h,Complex.zero_re] at ht
    norm_num at ht
  rw [boundary_eq hs,series_lap hs,mul_div_cancel_left₀ _ hv]
  exact lap_sub_one (measurable_scaled psi) scaled_bound hs

end

end Counting

end Septic.Price
