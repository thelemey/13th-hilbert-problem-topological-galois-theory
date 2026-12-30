import Septic.CurveIndexTrinomialLift
import Septic.CurveIndexPencilReduction
import Septic.CurveIndexPencilPole

/-! Записка 04. §§4, 7. Порядки однородных координат над конечными значениями и полюсами пучка. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}

theorem OnPencil.lift_ne (h : OnPencil j s x) (hj : j = 1 ∨ j = 2) (hs : s ≠ 0) :
    liftMark j x ≠ 0 :=
  (h.lift_root hj hs).ne (by omega) (lift_coefficients j hs).2

theorem OnPencil.lift_order (h : OnPencil 2 s x) (v : Valuation M ℤᵐ⁰) (hs : s ≠ 0) :
    2 * placeOrder v (liftMark 2 x) = placeOrder v x - placeOrder v s := by
  rw [← order_square _ (h.lift_ne (Or.inr rfl) hs),h.lift_square hs,
    order_div _ (h.nonzero hs) hs]

theorem OnPencil.finite_zero (h : OnPencil j s x) (hj : j = 1 ∨ j = 2)
    (hs : Value w s 0) (ho : placeOrder w.val s = 7) :
    placeOrder w.val x = 1 := by
  have he := h.regular (by omega) hs
  rcases he.eq_or_lt with hh | hh
  · have hl := w.val.map_add_le hh.le (map_one w.val).le
    have hu := value_iff.mp hs
    rw [map_zero,sub_zero] at hu
    have ha := congrArg w.val (show x^7 = s*(x+1)^j from h)
    rw [map_pow,hh,one_pow,map_mul,map_pow] at ha
    have hb := mul_le_mul_of_nonneg_left (show w.val (x+1)^j ≤ 1 from pow_le_one₀ zero_le' hl) (show 0 ≤ w.val s from zero_le')
    rw [mul_one,← ha] at hb
    exact (hu.not_ge hb).elim
  have hh' := h.zero_order hh
  omega

theorem OnPencil.finite_unit (h : OnPencil j s x) (hj : j = 1 ∨ j = 2)
    (hs : Value w s a) (hu : w.val s = 1) : placeOrder w.val x = 0 := by
  have he := h.regular (by omega) hs
  rcases he.eq_or_lt with hh | hh
  · exact order_of_unit _ hh
  have hh' := h.zero_order hh
  rw [order_of_unit _ hu] at hh'
  omega

theorem OnPencil.pole_heights (h : OnPencil j s x) (hj : j = 1 ∨ j = 2)
    (hs : 1 < v s) (ho : placeOrder v s = -(↑(Nat.lcm (7-j) j):ℤ)) :
    placeOrder v (liftMark j x) + (if j = 1 then 1 else -4) =
      if 1 < v x then 0 else 1 := by
  have hn : s ≠ 0 := by rintro rfl;simp at hs
  by_cases hx : 1 < v x
  · rw [if_pos hx]
    have he := h.pole hj hs hx
    rcases hj with rfl|rfl
    · norm_num [liftMark,Nat.lcm] at ho he ⊢
      omega
    have hl := h.lift_order v hn
    norm_num [Nat.lcm] at ho he ⊢
    omega
  rw [if_neg hx]
  have he := (h.unit hj hs (le_of_not_gt hx)).1
  rcases hj with rfl|rfl
  · simp [liftMark,he]
  have hl := h.lift_order v hn
  norm_num [Nat.lcm] at ho ⊢
  omega

end Septic.CurveIndex
