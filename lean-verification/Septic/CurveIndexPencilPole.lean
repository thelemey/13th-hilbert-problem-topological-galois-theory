import Septic.CurveIndexPencilZeros
import Septic.NinetyInfinity

/-! Записка 04. §§4, 7. Два типа меток над бесконечностью пучка. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}

theorem OnPencil.pole_relation (h : OnPencil j s x) (hj : 0 < j) (hs : 1 < v s) :
    7 * placeOrder v x = placeOrder v s + (j:ℤ)*placeOrder v (x+1) := by
  have hn : s ≠ 0 := by rintro rfl;simp at hs
  have he := congrArg (placeOrder v) (show x^7 = s*(x+1)^j from h)
  rw [order_power,order_mul _ hn (pow_ne_zero _ (h.shift hj)),order_power] at he
  exact he

theorem OnPencil.pole (h : OnPencil j s x) (hj : j = 1 ∨ j = 2)
    (hs : 1 < v s) (hx : 1 < v x) :
    (↑(7-j) : ℤ) * placeOrder v x = placeOrder v s := by
  have hh : placeOrder v (x+1) = placeOrder v x := by
    unfold placeOrder
    rw [v.map_add_eq_of_lt_left ((map_one v).trans_lt hx)]
  have he := h.pole_relation (by omega) hs
  rw [hh] at he
  rcases hj with rfl|rfl <;> norm_num at he ⊢ <;> omega

theorem OnPencil.unit (h : OnPencil j s x) (hj : j = 1 ∨ j = 2)
    (hs : 1 < v s) (hx : v x ≤ 1) :
    placeOrder v x = 0 ∧ 0 < placeOrder v (x+1) ∧
      (j:ℤ)*placeOrder v (x+1) = -placeOrder v s := by
  have hn : s ≠ 0 := by rintro rfl;simp at hs
  have hl := order_of_pole v hs
  have hu : v x = 1 := by
    apply hx.eq_or_lt.resolve_right
    intro ht
    have hh := h.zero_order ht
    have ho := (order_pos v (h.nonzero hn)).mpr ht
    omega
  have he := h.pole_relation (by omega) hs
  rw [order_of_unit _ hu] at he
  refine ⟨order_of_unit _ hu,?_⟩
  rcases hj with rfl|rfl <;> norm_num at he ⊢ <;> omega

end Septic.CurveIndex
