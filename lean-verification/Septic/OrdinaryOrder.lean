import Septic.SignLimit

/-! Записка 45. Локальный порядок любой тройки вне отмеченной метки. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {t w : Label → M} {p q s : M} {u : Label → Resid v.valuationSubring}
    {U r : Resid v.valuationSubring} {d : SignProfile} {i j k : Label}
def monoTriple' (A : Finset Label) (i j k : Label) : ℤ :=
  (if i ∈ A ∧ j ∈ A ∧ k ∈ A then 1 else 0) +
  (if i ∉ A ∧ j ∉ A ∧ k ∉ A then 1 else 0)

namespace SignLimit
variable (h : SignLimit v t w p q s u U r d)
include h

theorem minus_pos (hi : i ∉ d.A) : Reduces v.valuationSubring (w i) ((-r)*(u i-U)) := by
  rw [neg_mul]
  exact h.neg hi

theorem minus_neg (hi : i ∈ d.A) : Reduces v.valuationSubring (w i) (-((-r)*(u i-U))) := by
  rw [neg_mul,neg_neg]
  exact h.pos hi

variable [CharZero (Resid v.valuationSubring)]

theorem ordinary (hi : u i ≠ U) (hj : u j ≠ U) (hk : u k ≠ U)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    placeOrder v (signDet (t i) (t j) (t k) (w i) (w j) (w k)) =
      2 * placeOrder v (p-q) * monoTriple' d.A i j k := by
  have hs := h.unit.val_eq (pow_ne_zero 2 h.scale)
  have he := neg_ne_zero.mpr h.scale
  have ha := h.inj.ne hij
  have hb := h.inj.ne hik
  have hc := h.inj.ne hjk
  by_cases a : i ∈ d.A <;> by_cases b : j ∈ d.A <;> by_cases c : k ∈ d.A <;>
    simp only [monoTriple',a,b,c,not_true_eq_false,not_false_eq_true,
      true_and,false_and,and_false,if_true,if_false,add_zero,zero_add,mul_one,mul_zero]
  · exact common_sign_order (h.labels i) (h.labels j) (h.labels k) (h.pos a) (h.pos b) (h.pos c)
      h.scale hi hj hk ha hb hc (h.sq i) (h.sq j) (h.sq k) hs h.ne
  · rw [signDet_cycle,signDet_cycle]
    exact order_of_unit v (mixed_sign_order (h.labels k) (h.labels i) (h.labels j)
      (h.neg c) (h.pos a) (h.pos b) h.scale hk ha)
  · rw [signDet_cycle]
    exact order_of_unit v (mixed_sign_order (h.labels j) (h.labels k) (h.labels i)
      (h.neg b) (h.pos c) (h.pos a) h.scale hj hb.symm)
  · exact order_of_unit v (mixed_sign_order (h.labels i) (h.labels j) (h.labels k)
      (h.minus_neg a) (h.minus_pos b) (h.minus_pos c) he hi hc)
  · exact order_of_unit v (mixed_sign_order (h.labels i) (h.labels j) (h.labels k)
      (h.neg a) (h.pos b) (h.pos c) h.scale hi hc)
  · rw [signDet_cycle]
    exact order_of_unit v (mixed_sign_order (h.labels j) (h.labels k) (h.labels i)
      (h.minus_neg b) (h.minus_pos c) (h.minus_pos a) he hj hb.symm)
  · rw [signDet_cycle,signDet_cycle]
    exact order_of_unit v (mixed_sign_order (h.labels k) (h.labels i) (h.labels j)
      (h.minus_neg c) (h.minus_pos a) (h.minus_pos b) he hk ha)
  · exact common_sign_order (h.labels i) (h.labels j) (h.labels k)
      (h.minus_pos a) (h.minus_pos b) (h.minus_pos c)
      he hi hj hk ha hb hc (h.sq i) (h.sq j) (h.sq k) hs h.ne

end SignLimit
end Septic
