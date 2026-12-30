import Septic.CurveIndexPencilOrders

/-! Записка 04. §§4, 7. Три слоя с ветвлением и их точные мощности. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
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
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}

structure PencilLayers (k : Type) [Field k] [Algebra k M] (j : ℕ) (s : M) where
  two : Finset (Valuation M ℤᵐ⁰)
  seven : Finset (Valuation M ℤᵐ⁰)
  poles : Finset (Valuation M ℤᵐ⁰)
  two_mem : FiniteLayer s (criticalParameter j k) two
  seven_mem : FiniteLayer s (0:k) seven
  poles_mem : ∀ v, v ∈ poles ↔ CurvePlace k v ∧ placeOrder v s < 0
  two_card : two.card = 2520
  seven_card : seven.card = 720
  poles_card : poles.card = 5040 / Nat.lcm (7-j) j

theorem PencilModel.layers [IsAlgClosed k] [CharZero k] [CharZero M] (m : PencilModel k j s z) :
    Nonempty (PencilLayers k j s) := by
  have h := m.fields.1
  obtain ⟨A,hA,h₂⟩ := h.layer m.trans (criticalParameter j k)
  obtain ⟨B,hB,h₇⟩ := h.layer m.trans 0
  obtain ⟨C,hC,hₚ⟩ := pole_divisor m.trans (finite_parameter h.fg h.trdeg m.trans)
  refine ⟨A,B,C,hA,hB,hC,?_,?_,?_⟩
  · have hh := m.finite_size hA h₂
    rw [if_neg (critical_data m.shape k).1,if_pos rfl] at hh
    omega
  · have hh := m.finite_size hB h₇
    rw [if_pos rfl] at hh
    omega
  have hh (v) (hv : v ∈ C) := m.pole_order ((hC v).mp hv).1 ((hC v).mp hv).2
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,m.degree] at hₚ
  rcases m.shape with rfl|rfl <;> norm_num [Nat.lcm] at hₚ ⊢ <;> omega

end Septic.CurveIndex
