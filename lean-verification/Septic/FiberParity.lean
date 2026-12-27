import Septic.FiberSupport
import Septic.FiberRatio

/-! Записка 45, лемма 2. Совпадение чётностей кратностей во всех
семи слоях. Аргумент действует и в полюсах. -/
namespace Septic.BranchFiber
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}

theorem order_identity (h : BranchFiber y t p q s) (hv : SeparatedValues v t)
    (i j : Label) :
    (fiberMult v p (t i) : ℤ) - fiberMult v p (t j) -
      ((fiberMult v q (t i) : ℤ) - fiberMult v q (t j)) =
      2 * placeOrder v (y i / y j) := by
  rw [hv.difference h.left,hv.difference h.right,← order_square v
    (div_ne_zero (h.nonzero i) (h.nonzero j)),h.ratio,
    order_div v (mul_ne_zero (h.left i) (h.right j)) (mul_ne_zero (h.right i) (h.left j)),
    order_mul v (h.left i) (h.right j), order_mul v (h.right i) (h.left j)]
  omega

theorem fiber_parity (h : BranchFiber y t p q s) (hv : SeparatedValues v t) (i : Label) :
    fiberMult v p (t i) % 2 = fiberMult v q (t i) % 2 := by
  obtain ⟨a,ha⟩ := hv.support h.left
  obtain ⟨b,hb⟩ := hv.support h.right
  have he : ∀ a b : Label, ∃ j, j ≠ a ∧ j ≠ b := by decide
  obtain ⟨j,h₁,h₂⟩ := he a b
  have hz := h.order_identity hv i j
  rw [ha j h₁,hb j h₂] at hz
  omega

theorem odd_coincidence (h : BranchFiber y t p q s) (hv : SeparatedValues v t)
    (i : Label) (ho : fiberMult v p (t i) % 2 = 1) :
    0 < placeOrder v (p-q) := by
  have he := h.fiber_parity hv i
  unfold fiberMult at he ho
  have hp := (order_pos v (h.left i)).mp (by omega)
  have hq := (order_pos v (h.right i)).mp (by omega)
  apply (order_pos v (sub_ne_zero.mpr h.distinct)).mpr
  rw [show p-q = (t i-q)-(t i-p) by ring]
  exact (v.map_sub _ _).trans_lt (max_lt hq hp)

end Septic.BranchFiber
