import Septic.FrameOrder

/-! Записка 51. Сохранение порядка совпадения. Поведение над бесконечностью. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

theorem Good.distance {s : M} (h : Good v a b c d)
    (he : (c*p+d)*q = a*p+b) (hf : (c*r+d)*s = a*r+b) (hne : p ≠ r) :
    diagonalOrder v q s = diagonalOrder v p r := by
  have hh : (c*p+d)*(c*r+d)*(q-s) = (a*d-b*c)*(p-r) := by
    linear_combination (c*r+d)*he-(c*p+d)*hf
  have hn := mul_ne_zero h.ne (sub_ne_zero.mpr hne)
  have he' := order_mul v (mul_ne_zero (h.den he) (h.den hf))
    (right_ne_zero_of_mul (hh.trans_ne hn))
  rw [hh,order_mul v h.ne (sub_ne_zero.mpr hne),order_of_unit v h.det,
    order_mul v (h.den he) (h.den hf)] at he'
  unfold diagonalOrder
  rw [h.poles he,h.poles hf]
  omega

theorem leading_order (ha : a ≠ 0 → v a = 1) (hb : b ≠ 0 → v b = 1) (hp : 1 < v p) :
    placeOrder v (a*p+b) = 0 ∨ placeOrder v (a*p+b) = placeOrder v p := by
  by_cases hn : a = 0
  · left
    rw [hn,zero_mul,zero_add]
    by_cases hz : b = 0
    · simp [hz,placeOrder]
    exact order_of_unit v (hb hz)
  right
  have hh : v b ≤ 1 := by
    by_cases hz : b = 0
    · simp [hz]
    exact (hb hz).le
  have he : v (a*p+b) = v (a*p) := by
    apply v.map_eq_of_sub_lt
    rw [add_sub_cancel_left,map_mul,ha hn,one_mul]
    exact hh.trans_lt hp
  rw [placeOrder,he,map_mul,ha hn,one_mul,placeOrder]

theorem Good.large (h : Good v a b c d) (he : (c*p+d)*q = a*p+b)
    (ha : a ≠ 0 → v a = 1) (hb : b ≠ 0 → v b = 1)
    (hc : c ≠ 0 → v c = 1) (hd : d ≠ 0 → v d = 1) (hp : 1 < v p) (hq : q ≠ 0) :
    placeOrder v q = 0 ∨ |placeOrder v q| = poleOrder v p := by
  have hn := leading_order ha hb hp
  rw [← he,order_mul v (h.den he) hq] at hn
  have hm := leading_order hc hd hp
  have ht := order_of_pole v hp
  rw [abs_eq_max_neg]
  unfold poleOrder
  omega

end Septic.Parameters
