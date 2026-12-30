import Septic.PricePNTTauberian
import Septic.PricePNTBoundary
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Записка 58. §3. Теорема о распределении простых чисел в форме для функции ψ. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Real Asymptotics

theorem error_slow : Slow errorTerm := by
  have he (t : ℝ) : 1 + errorTerm t = psi ⌊exp t⌋₊ / exp t := by
    unfold errorTerm scaled
    ring
  constructor
  · intro t
    rw [he]
    exact div_nonneg (psi_nonneg _) (exp_pos _).le
  intro x y h
  simp only [he,div_mul_cancel₀ _ (exp_pos _).ne']
  exact psi_mono (Nat.floor_mono (exp_le_exp.mpr h))

theorem error_zero : Tendsto errorTerm atTop (𝓝 0) :=
  tauberian measurable_error error_bound error_slow boundary_continuous error_lap

theorem psi_limit : Tendsto (fun n : ℕ => psi n / n) atTop (𝓝 1) := by
  have hh := error_zero.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht := hh.add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply,errorTerm,scaled,exp_log hp,Nat.floor_natCast,sub_add_cancel]

def remainder (n : ℕ) := (n:ℝ) - log (L n)

theorem lcm_asymptotic : remainder =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun h => ((Nat.cast_pos (α:=ℝ) |>.mpr hn).ne' h).elim
  have ht := psi_limit.const_sub 1
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [remainder,sub_div,div_self (Nat.cast_pos (α:=ℝ) |>.mpr hn).ne',psi_log]

end

end Counting

end Septic.Price
