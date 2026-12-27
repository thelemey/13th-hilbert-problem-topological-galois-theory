import Septic.Reduction
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! Записки 45–46. Целый порядок ненулевого элемента при
мультипликативном нормировании. Кратность в слое учитывает только
положительную часть порядка. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) {a b : M}

noncomputable def placeOrder (a : M) : ℤ := -(v a).log

noncomputable def fiberMult (p t : M) : ℕ := (placeOrder v (t-p)).toNat

theorem val_ne_zero (ha : a ≠ 0) : v a ≠ 0 := by
  intro he
  have hh := congrArg v (mul_inv_cancel₀ ha)
  rw [map_mul,he,zero_mul,map_one] at hh
  exact zero_ne_one hh

theorem order_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    placeOrder v (a*b) = placeOrder v a + placeOrder v b := by
  rw [placeOrder,map_mul,WithZero.log_mul (val_ne_zero v ha) (val_ne_zero v hb)]
  unfold placeOrder
  omega

theorem order_div (ha : a ≠ 0) (hb : b ≠ 0) :
    placeOrder v (a/b) = placeOrder v a - placeOrder v b := by
  rw [placeOrder,v.map_div,WithZero.log_div (val_ne_zero v ha) (val_ne_zero v hb)]
  unfold placeOrder
  omega

theorem order_square (ha : a ≠ 0) : placeOrder v (a^2) = 2 * placeOrder v a := by
  rw [pow_two,order_mul v ha ha,two_mul]

theorem order_pos (ha : a ≠ 0) : 0 < placeOrder v a ↔ v a < 1 := by
  rw [placeOrder,neg_pos,← WithZero.log_lt_log (val_ne_zero v ha) (one_ne_zero : (1:ℤᵐ⁰) ≠ 0),
    WithZero.log_one]

theorem order_neg (ha : a ≠ 0) : placeOrder v a < 0 ↔ 1 < v a := by
  rw [placeOrder,neg_neg_iff_pos,← WithZero.log_lt_log (one_ne_zero : (1:ℤᵐ⁰) ≠ 0)
    (val_ne_zero v ha),WithZero.log_one]

theorem order_of_unit (ha : v a = 1) : placeOrder v a = 0 := by
  simp [placeOrder,ha]

end Septic
