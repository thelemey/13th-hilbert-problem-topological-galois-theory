import Septic.PricePNTLimit
import Septic.PriceProfile

/-! Записка 58. §3. Двусторонняя логарифмическая оценка и сверхэкспоненциальный рост. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open Real
open scoped Nat
variable {n m : ℕ}

theorem log_lower (hm : 0 < m) (hd : n ! / L n ∣ m) :
    (n:ℝ) * log n - 2*n + remainder n ≤ log m := by
  have he := Nat.mul_dvd_mul hd (dvd_refl (L n))
  rw [Nat.div_mul_cancel (lcm_factorial n)] at he
  have ht := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hm (lcm_pos n)) he))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr (lcm_pos n).ne')] at ht
  unfold remainder
  linarith [Cost.factorial_lower n]

theorem superexponential (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → n ! / L n ∣ m → r^n < (m:ℝ) := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually (eventually_gt_atTop (log r+1+D)),eventually_gt_atTop 0]
    with n ht hn
  change log r + 1 + D < log n at ht
  intro m hm hd
  rw [← log_lt_log_iff (pow_pos hr _) (Nat.cast_pos.mpr hm),log_pow]
  refine lt_of_lt_of_le ?_ (log_lower hm hd)
  have he := mul_lt_mul_of_pos_left ht (Nat.cast_pos (α:=ℝ) |>.mpr hn)
  have hc : log (L n) ≤ D*n := by rw [← psi_log];exact psi_upper n
  unfold remainder
  linarith

open Cost Torus Descent
variable {k M P : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [CharZero k] [IsAlgClosed k] [CharZero M] [IsAlgClosed M]
    {s : ℕ} {v : Fin s → P} {σ : Equiv.Perm (Fin n) →* (P ≃ₐ[k] P)}

theorem symmetric_log (j : P →ₐ[k] M) (hn : 3 ≤ n) (hi : AlgebraicIndependent k v)
    (ht : generated k v = ⊤) (hu : Function.Injective σ) (hl : LinearAction σ v) :
    (n:ℝ) * log n - 2*n + remainder n ≤ log (price σ j 1) ∧
    log (price σ j 1) ≤ log ((n-2)! : ℝ) := by
  obtain ⟨hm,hd,hb⟩ := symmetric_bounds j hn hi ht hu hl
  exact ⟨Counting.log_lower hm.1 hd,
    log_le_log (Nat.cast_pos.mpr hm.1) (Nat.cast_le.mpr hb)⟩

end

end Counting

end Septic.Price
