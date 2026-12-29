import Septic.WildIndex
import Septic.WildSplitting

/-! Записка 56. §3 и §6. Ветвление над простым и двойным полюсом. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)

theorem step_large {a : L} (ha : 1 < w a) : w (a^17-a) = w a ^ 17 := by
  have hh : w a < w (a^17) := by
    rw [map_pow]
    simpa only [pow_one] using pow_lt_pow_right₀ ha (by decide : 1 < (17:ℕ))
  rw [w.map_sub_eq_of_lt_left hh,map_pow]

include hz

theorem step_pole : 1 < w z ↔ 1 < w (algebraMap K L b) := by
  rw [← hz]
  constructor
  · intro hh
    rw [step_large hh]
    exact one_lt_pow₀ hh (by decide)
  contrapose!
  intro hh
  exact w.map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le' hh) hh

omit [Algebra k L] in
theorem step_order (hv : CurvePlace k v) (ha : AbovePlace v w) (hb : 1 < v b) :
    1 < w z ∧ 17 * placeOrder w z = ramIndex v w * placeOrder v b := by
  have hn : b ≠ 0 := fun h => by simp [h] at hb
  have ho : placeOrder w (algebraMap K L b) < 0 := by
    rw [ha.order hv hn]
    exact mul_neg_of_pos_of_neg (ha.pos hv) (order_of_pole v hb)
  have he := (step_pole hz).mpr ((order_neg w
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn)).mp ho)
  refine ⟨he,?_⟩
  have ht : placeOrder w (z^17) = placeOrder w (algebraMap K L b) := by
    rw [← hz,placeOrder,map_pow,placeOrder,step_large he]
  rw [ha.order hv hn,p_order] at ht
  exact ht

include hg

theorem step_ramified [FiniteDimensional K L] (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) (hb : placeOrder v b = -1 ∨ placeOrder v b = -2) :
    ramIndex v w = 17 ∧ placeOrder w z = placeOrder v b ∧ finrank K L = 17 := by
  have hn : b ≠ 0 := by rintro rfl; simp [placeOrder] at hb
  have ho := (step_order hz hv ha ((order_neg v hn).mp (by omega))).2
  have he := index_le hv hw ha
  have hp := ha.pos hv
  have hd := step_bound hz hg
  rcases hb with hh|hh <;> rw [hh] at ho <;> omega

end Septic.Wild
