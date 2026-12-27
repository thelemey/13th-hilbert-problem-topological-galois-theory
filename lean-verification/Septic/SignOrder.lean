import Septic.SignResidue

/-! Записка 45, лемма 3. Точный порядок при общем знаке
из произведения четырёх определителей, без разложения корней в ряд. -/
namespace Septic
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {a b c x y z s p q : M} {A B C r u : Resid v.valuationSubring}

theorem mixed_sign_order [CharZero (Resid v.valuationSubring)]
    (ha : Reduces v.valuationSubring a A) (hb : Reduces v.valuationSubring b B)
    (hc : Reduces v.valuationSubring c C) (hx : Reduces v.valuationSubring x (-(r*(A-u))))
    (hy : Reduces v.valuationSubring y (r*(B-u))) (hz : Reduces v.valuationSubring z (r*(C-u)))
    (hr : r ≠ 0) (ha' : A ≠ u) (hbc : B ≠ C) :
    v (signDet a b c x y z) = 1 :=
  (reduces_signDet ha hb hc hx hy hz).val_eq (signDet_mixed hr ha' hbc)

theorem common_sign_order [CharZero (Resid v.valuationSubring)]
    (ha : Reduces v.valuationSubring a A) (hb : Reduces v.valuationSubring b B)
    (hc : Reduces v.valuationSubring c C) (hx : Reduces v.valuationSubring x (r*(A-u)))
    (hy : Reduces v.valuationSubring y (r*(B-u))) (hz : Reduces v.valuationSubring z (r*(C-u)))
    (hr : r ≠ 0) (ha' : A ≠ u) (hb' : B ≠ u) (hc' : C ≠ u)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (ex : x^2 = s*((a-p)*(a-q))) (ey : y^2 = s*((b-p)*(b-q)))
    (ez : z^2 = s*((c-p)*(c-q))) (hs : v s = 1) (hp : p ≠ q) :
    placeOrder v (signDet a b c x y z) = 2*placeOrder v (p-q) := by
  have h₁ := mixed_sign_order ha hb hc hx.negative hy hz hr ha' hbc
  have h₂ : v (signDet a b c x (-y) z) = 1 := by
    rw [signDet_cycle]
    exact mixed_sign_order hb hc ha hy.negative hz hx hr hb' hac.symm
  have h₃ : v (signDet a b c (-x) (-y) z) = 1 := by
    have hh := mixed_sign_order hc ha hb hz.negative hx hy hr hc' hab
    rw [signDet_cycle] at hh
    simpa only [signDet_reverse,neg_neg,map_neg] using
      (show v (signDet a b c (-x) (-y) (- -z)) = 1 by rw [signDet_reverse,v.map_neg,hh])
  have he := congrArg v (sign_product ex ey ez)
  simp only [map_mul,map_pow,h₁,h₂,h₃,hs,(ha.sub hb).val_eq (sub_ne_zero.mpr hab),
    (ha.sub hc).val_eq (sub_ne_zero.mpr hac),(hb.sub hc).val_eq (sub_ne_zero.mpr hbc),
    one_pow,mul_one,one_mul] at he
  rw [← order_square v (sub_ne_zero.mpr hp),placeOrder,placeOrder,he,v.map_pow]

end Septic
