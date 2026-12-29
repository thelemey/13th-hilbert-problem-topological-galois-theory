import Septic.NinetyIndices
import Septic.NinetyInfinity

/-! Записка 52. Три приведённых слоя и их степени. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}

structure Layers (l : k) (s : M) where
  two : Finset (Valuation M ℤᵐ⁰)
  four : Finset (Valuation M ℤᵐ⁰)
  seven : Finset (Valuation M ℤᵐ⁰)
  two_mem : FiniteLayer s (branch l) two
  four_mem : FiniteLayer s (0:k) four
  seven_mem : ∀ v, v ∈ seven ↔ CurvePlace k v ∧ placeOrder v s < 0
  two_card : two.card = 1260
  four_card : four.card = 630
  seven_card : seven.card = 360

omit [IsAlgClosed k] [CharZero k] [CharZero M] in
theorem finite_value (h : FiniteLayer s a S) (hv : v ∈ S) :
    Value (⟨v,((h v).mp hv).1⟩ : Place k M) s a := by
  rw [value_iff]
  change v (s-algebraMap k M a) < 1
  rw [← neg_sub,v.map_neg]
  exact ((h v).mp hv).2

include m

theorem Model.layer_size (h : FiniteLayer s a S)
    (ht : ∑ v ∈ S, placeOrder v (algebraMap k M a - s) = (finrank k⟮s⟯ M : ℤ)) :
    (S.card : ℤ) * (if a = 0 then 4 else if a = branch l then 2 else 1) = 2520 := by
  have hh (v) (hv : v ∈ S) := m.order_finite (finite_value h hv)
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,m.properties.2.2.1] at ht
  exact ht

theorem Model.pole_order (hv : CurvePlace k v) (hn : placeOrder v s < 0) :
    placeOrder v s = -7 :=
  m.order_seven (w:=⟨v,hv⟩) (lt_of_not_ge fun hh => hn.not_ge (order_nonneg v hh))

theorem Model.layers : Nonempty (Layers l s) := by
  have h := m.properties.1
  obtain ⟨A,hA,h₂⟩ := h.layer m.trans (branch l)
  obtain ⟨B,hB,h₄⟩ := h.layer m.trans 0
  obtain ⟨C,hC,h₇⟩ := pole_divisor m.trans (finite_parameter h.fg h.trdeg m.trans)
  refine ⟨A,B,C,hA,hB,hC,?_,?_,?_⟩
  · have hh := m.layer_size hA h₂
    rw [if_neg m.parameter.branch_ne,if_pos rfl] at hh
    omega
  · have hh := m.layer_size hB h₄
    rw [if_pos rfl] at hh
    omega
  have hh (v) (hv : v ∈ C) := m.pole_order ((hC v).mp hv).1 ((hC v).mp hv).2
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,m.properties.2.2.1] at h₇
  omega

end Septic.Ninety
