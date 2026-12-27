import Septic.MarkedOrders

/-! Записка 45, §5. Определитель тройки с отмеченной меткой.
Одинаковые знаки дают соответствующий порядок из (5). -/
namespace Septic.MarkedAt
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {p q s j w a x b y c z : M} {u r J B C : Resid v.valuationSubring}
    [CharZero (Resid v.valuationSubring)]

theorem common_order (h : MarkedAt v p q s j w a x u r J)
    (hb : Reduces v.valuationSubring b B) (hc : Reduces v.valuationSubring c C)
    (hb' : B ≠ u) (hc' : C ≠ u) (hbc : B ≠ C)
    (hy : Reduces v.valuationSubring y (r*(B-u))) (hz : Reduces v.valuationSubring z (r*(C-u)))
    (ey : y^2 = s*((b-p)*(b-q))) (ez : z^2 = s*((c-p)*(c-q))) :
    placeOrder v (signDet a b c x y z) = placeOrder v (deviation p q j w a x) := by
  let d := deviation p q j w a x
  have hd : d ≠ 0 := h.deviation_ne
  have hu := reduces_midTerm h.left h.right h.ref
  have hn := mul_ne_zero (two_ne_zero : (2 : Resid v.valuationSubring) ≠ 0)
    (sub_ne_zero.mpr h.anchor)
  have he : signDet a b c x y z / d =
      signDet a b c 1 (deviation p q j w b y / d) (deviation p q j w c z / d) /
      midTerm p q j := by
    rw [eq_div_iff (hu.ne_zero hn),div_mul_eq_mul_div,mul_comm (signDet _ _ _ _ _ _),
      deviation_det p q j w]
    change signDet a b c d _ _ / d = _
    unfold signDet
    field_simp
  have hr := reduces_signDet h.label hb hc (Reduces.one _)
    (h.smaller_error hb hb' hy ey) (h.smaller_error hc hc' hz ez)
  have hh := hr.div hu hn
  rw [← he] at hh
  apply hh.order_same hd
  simp only [signDet,mul_one,mul_zero,add_zero]
  exact div_ne_zero (sub_ne_zero.mpr hbc) hn

theorem mixed_order (h : MarkedAt v p q s j w a x u r J)
    (hb : Reduces v.valuationSubring b B) (hc : Reduces v.valuationSubring c C)
    (hb' : B ≠ u) (hc' : C ≠ u)
    (hy : Reduces v.valuationSubring y (-(r*(B-u)))) (hz : Reduces v.valuationSubring z (r*(C-u))) :
    placeOrder v (signDet a b c x y z) = 0 := by
  rw [signDet_cycle]
  apply order_of_unit
  exact mixed_sign_order hb hc h.label hy hz (by simpa using h.zero) h.scale hb' hc'

end Septic.MarkedAt
