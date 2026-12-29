import Septic.RegularTrace

/-! Записка 49, §7. Оценки на короткой модели в местах
с малой ординатой и в полюсах абсциссы. -/
namespace Septic.InvariantForm
open scoped Classical WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    {d : Derivation F M M} {x y u : M} {v : Valuation M ℤᵐ⁰}



theorem speed_unit (hv : CurvePlace F v) (hu : v u = 1) (hu' : v (u+1) = 1)
    (hx : v x ≤ 1) (hy : v y < 1) (he : y^2 = x^3+3*u*x+2*u) :
    v (3*x^2+3*u) = 1 := by
  have hc (i : ℕ) (hi : i ≠ 0) : v (i:M) = 1 :=
    val_one_of_order (Nat.cast_ne_zero.mpr hi) (by simpa only [map_natCast] using hv.constant_order (i:F))
  have h₃ : v (3:M) = 1 := by simpa using hc 3 (by decide)
  have h₂ : v (2:M) = 1 := by simpa using hc 2 (by decide)
  rw [← mul_add,map_mul,h₃,one_mul]
  have hm : v (x^2+u) ≤ 1 := v.map_add_le (by rw [map_pow]; exact pow_le_one₀ zero_le' hx) hu.le
  apply hm.eq_or_lt.resolve_right
  intro hl
  have hvy : v (y^2) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hy (by decide)
  have ha : v (x+1) < 1 := by
    have hh := (v.map_sub (y^2) (x*(x^2+u))).trans_lt (max_lt hvy
      ((val_mul_bound hx le_rfl).trans_lt hl))
    rw [show y^2-x*(x^2+u) = 2*u*(x+1) by rw [he]; ring,map_mul,map_mul,h₂,hu,one_mul,
      one_mul] at hh
    exact hh
  have hb : v (x-1) ≤ 1 := v.map_sub_le hx (map_one v).le
  have hh := (v.map_sub (x^2+u) ((x-1)*(x+1))).trans_lt
    (max_lt hl ((val_mul_bound hb le_rfl).trans_lt ha))
  rw [show x^2+u-(x-1)*(x+1) = u+1 by ring,hu'] at hh
  exact lt_irrefl _ hh

omit [CharZero M] in
theorem speed_pole (hv : CurvePlace F v) (hu : v u ≤ 1)
    (hx : 1 < v x) (hy : y ≠ 0) (he : y^2 = x^3+3*u*x+2*u) :
    2*placeOrder v y = 3*placeOrder v x := by
  have hc (i : ℕ) : v (i:M) ≤ 1 := by simpa only [map_natCast] using hv.2 (i:F)
  have h₃ : v (3:M) ≤ 1 := by simpa using hc 3
  have h₂ : v (2:M) ≤ 1 := by simpa using hc 2
  have hh : v (y^2) = v (x^3) := by
    apply v.map_eq_of_sub_lt
    rw [show y^2-x^3 = 3*u*x+2*u by rw [he]; ring,map_pow]
    have hn : v x < v x^3 := by
      simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1 < (3:ℕ) by decide)
    exact (v.map_add_le (val_mul_bound (val_mul_bound h₃ hu) le_rfl)
      (val_mul_bound h₂ (hu.trans hx.le))).trans_lt hn
  rw [← order_square v hy,placeOrder,hh]
  exact (show placeOrder v (x^3) = 3*placeOrder v x by
    simpa only [zpow_natCast] using order_zpow v x ((3:ℕ):ℤ))

end Septic.InvariantForm
