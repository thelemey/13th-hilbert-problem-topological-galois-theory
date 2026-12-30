import Septic.CurveIndexPencilSign
import Septic.CurveIndexPencilSections

/-! Записка 04. §§4, 7. Дивизоры обоих параметров пучка. -/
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
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
open Price
variable (B : PencilLayers k j s)
include m B

theorem PencilModel.parameter_order (hv : CurvePlace k v) :
    placeOrder v s = if v ∈ B.seven then 7 else
      if v ∈ B.poles then (if j = 1 then -6 else -10) else 0 := by
  by_cases hz : v ∈ B.seven
  · rw [if_pos hz,m.parameter_zero B hz]
  rw [if_neg hz]
  by_cases hp : v ∈ B.poles
  · rw [if_pos hp,m.pole_order hv ((B.poles_mem _).mp hp).2]
    rcases m.shape with rfl|rfl <;> decide
  rw [if_neg hp]
  exact le_antisymm (le_of_not_gt fun h => hz (B.zero_iff.mpr ⟨hv,(order_pos v m.ne).mp h⟩))
    (le_of_not_gt fun h => hp ((B.poles_mem v).mpr ⟨hv,h⟩))

theorem PencilModel.sign_order (hv : CurvePlace k v) :
    placeOrder v (evenParameter s z) = if v ∈ B.two then 1 else
      if v ∈ B.poles then (if j = 1 then -3 else -5) else 0 := by
  have he := m.even_order hv
  by_cases ht : v ∈ B.two
  · have hh : placeOrder v (algebraMap k M (criticalParameter j k) - s) = 2 := by
      have hh := m.finite_order (finite_value B.two_mem ht)
      rw [if_neg (critical_data m.shape k).1,if_pos rfl] at hh
      exact hh
    rw [if_pos ht]
    omega
  rw [if_neg ht]
  by_cases hp : v ∈ B.poles
  · have hl := (order_neg v m.ne).mp ((B.poles_mem _).mp hp).2
    have hh : placeOrder v (algebraMap k M (criticalParameter j k) - s) = placeOrder v s := by
      unfold placeOrder
      rw [← neg_sub,v.map_neg,v.map_sub_eq_of_lt_left ((hv.2 _).trans_lt hl)]
    rw [if_pos hp]
    rw [hh,m.pole_order hv ((B.poles_mem _).mp hp).2] at he
    rcases m.shape with rfl|rfl <;> norm_num [Nat.lcm] at he ⊢ <;> omega
  rw [if_neg hp]
  have hl : v s ≤ 1 := le_of_not_gt fun hh => hp ((B.poles_mem _).mpr ⟨hv,order_of_pole _ hh⟩)
  have hh := order_of_unit v (le_antisymm (v.map_sub_le (hv.2 (criticalParameter j k)) hl)
    (le_of_not_gt fun hh => ht ((B.two_mem v).mpr ⟨hv,hh⟩)))
  omega

end Septic.CurveIndex
