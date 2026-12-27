import Septic.MarkedData

/-! Записка 45, формула (5). Два положительных порядка
с суммой 2m. Сравнение с каждой неотмеченной координатой
того же знака. -/
namespace Septic.MarkedAt
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {p q s j w a x b y : M} {u r J B : Resid v.valuationSubring}

theorem factor_ne (h : MarkedAt v p q s j w a x u r J) : errorFactor p q s j a ≠ 0 := by
  intro he
  have hh := h.factor_unit
  rw [he,map_zero] at hh
  exact zero_ne_one hh

theorem deviation_ne (h : MarkedAt v p q s j w a x u r J) : deviation p q j w a x ≠ 0 := by
  have hn := mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h.ne)) h.factor_ne
  rw [← deviation_product h.ref_sq h.sq] at hn
  exact left_ne_zero_of_mul hn

theorem order_pair (h : MarkedAt v p q s j w a x u r J) :
    0 < placeOrder v (deviation p q j w a x) ∧
    0 < placeOrder v (deviation p q j (-w) a x) ∧
    placeOrder v (deviation p q j w a x) + placeOrder v (deviation p q j (-w) a x) =
      2 * placeOrder v (p-q) := by
  refine ⟨h.reduces_zero.order_positive h.deviation_ne,
    h.flip.reduces_zero.order_positive h.flip.deviation_ne,?_⟩
  rw [← order_mul v h.deviation_ne h.flip.deviation_ne,deviation_product h.ref_sq h.sq,
    order_mul v (pow_ne_zero 2 (sub_ne_zero.mpr h.ne)) h.factor_ne,
    order_of_unit v h.factor_unit,add_zero,order_square v (sub_ne_zero.mpr h.ne)]

theorem smaller_error [CharZero (Resid v.valuationSubring)]
    (h : MarkedAt v p q s j w a x u r J)
    (hb : Reduces v.valuationSubring b B) (hb' : B ≠ u)
    (hy : Reduces v.valuationSubring y (r*(B-u))) (ey : y^2 = s*((b-p)*(b-q))) :
    Reduces v.valuationSubring (deviation p q j w b y / deviation p q j w a x) 0 := by
  have hu := ((reduces_midTerm h.left h.right h.ref).mul hy).sub
    (h.root.negative.mul (reduces_midTerm h.left h.right hb))
  rw [show 2*(J-u)*(r*(B-u)) - -(r*(J-u))*(2*(B-u)) =
      4*r*(J-u)*(B-u) by ring] at hu
  have hn : 4*r*(J-u)*(B-u) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) h.scale) (sub_ne_zero.mpr h.anchor))
    (sub_ne_zero.mpr hb')
  rw [deviation_ratio h.ref_sq h.sq ey h.deviation_ne (hu.ne_zero hn) h.factor_ne]
  have hc := reduces_errorFactor h.left h.right h.unit h.ref h.label
  have hd := reduces_errorFactor h.left h.right h.unit h.ref hb
  have he : errorFactor u u (r^2) J u ≠ 0 := by
    intro he
    have hh := hc.val_lt.mpr he
    rw [h.factor_unit] at hh
    exact lt_irrefl _ hh
  simpa only [mul_zero,zero_div] using
    (hd.mul h.flip.reduces_zero).div (hc.mul hu) (mul_ne_zero he hn)

end Septic.MarkedAt
