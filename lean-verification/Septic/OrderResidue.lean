import Septic.PlaceOrder

/-! Записка 45, §§4–5. Порядки и редукция в поле вычетов
одного и того же целочисленного нормирования. -/
namespace Septic
open IsLocalRing
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰} {x y : M}
    {a b : Resid v.valuationSubring}

theorem Reduces.negative {V : ValuationSubring M} {u : Resid V} (h : Reduces V x u) :
    Reduces V (-x) (-u) := by
  simpa only [zero_sub] using (Reduces.zero V).sub h

theorem Reduces.val_le (h : Reduces v.valuationSubring x a) : v x ≤ 1 := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property

theorem Reduces.val_lt (h : Reduces v.valuationSubring x a) : v x < 1 ↔ a = 0 := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  rfl

theorem Reduces.val_eq (h : Reduces v.valuationSubring x a) (ha : a ≠ 0) : v x = 1 :=
  le_antisymm h.val_le (le_of_not_gt (fun he => ha (h.val_lt.mp he)))

theorem Reduces.order_zero (h : Reduces v.valuationSubring x a) (ha : a ≠ 0) :
    placeOrder v x = 0 := order_of_unit v (h.val_eq ha)

theorem Reduces.order_positive (h : Reduces v.valuationSubring x 0) (hx : x ≠ 0) :
    0 < placeOrder v x := (order_pos v hx).mpr (h.val_lt.mpr rfl)

theorem Reduces.order_same (h : Reduces v.valuationSubring (x/y) a)
    (hy : y ≠ 0) (ha : a ≠ 0) : placeOrder v x = placeOrder v y := by
  have hx : x ≠ 0 := fun he => h.ne_zero ha (by rw [he,zero_div])
  exact sub_eq_zero.mp ((order_div v hx hy).symm.trans (h.order_zero ha))

end Septic
