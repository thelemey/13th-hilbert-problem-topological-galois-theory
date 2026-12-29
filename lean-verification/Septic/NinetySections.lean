import Septic.NinetyDivisor

/-! Записка 52. Пространство сечений дивизора и действие группы Галуа. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem val_bound (hx : x ≠ 0) (n : ℤ) :
    v x ≤ WithZero.exp n ↔ 0 ≤ placeOrder v x + n := by
  rw [← WithZero.exp_log (val_ne_zero v hx),WithZero.exp_le_exp,placeOrder]
  omega

namespace Layers
variable (B : Layers l s)

noncomputable def sections : Submodule k M where
  carrier := {x | ∀ w : Place k M, w.val x ≤ WithZero.exp (B.coeff w.val)}
  zero_mem' := fun _ => by rw [map_zero]; exact WithZero.zero_le _
  add_mem' := fun hx hy w => w.val.map_add_le (hx w) (hy w)
  smul_mem' := fun a _ hx w => by
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left (WithZero.zero_le _) (w.property.2 a)).trans (hx w)

theorem section_iff (hx : x ≠ 0) :
    x ∈ B.sections ↔ ∀ w : Place k M, 0 ≤ placeOrder w.val x + B.coeff w.val :=
  forall_congr' fun _ => val_bound hx _

theorem translate (g : M ≃ₐ[k⟮s⟯] M) (hx : x ∈ B.sections) : g x ∈ B.sections := by
  intro w
  have hh := hx (g⁻¹ • w)
  rw [B.invariant_coeff] at hh
  exact hh

theorem degree_section [CharZero M] [IsAlgClosed k] (h : CurveField k M) (x : M) :
    ∃ S : Finset (Valuation M ℤᵐ⁰), (∀ v ∈ S, CurvePlace k v) ∧
      (∀ w : Place k M, placeOrder w.val x + B.coeff w.val ≠ 0 → w.val ∈ S) ∧
      ∑ v ∈ S, (placeOrder v x + B.coeff v) = 90 := by
  obtain ⟨A,hA,hx⟩ := h.support {x}
  let S := A ∪ B.support
  have hv : ∀ v ∈ S, CurvePlace k v := fun v h' =>
    (mem_union.mp h').elim (hA v) (B.supported.valid v)
  have hc : Support k B.coeff S := ⟨hv,fun v hn => mem_union_right _ (B.supported.cover v hn)⟩
  have hu : Supported k S x := fun v h' hn => mem_union_left _ (hx x (by simp) v h' hn)
  refine ⟨S,hv,?_,?_⟩
  · intro w hn
    by_contra ht
    exact hn (by rw [not_ne_iff.mp (mt (hu _ w.property) ht),
      not_ne_iff.mp (mt (hc.cover _) ht),add_zero])
  rw [sum_add_distrib,h.sum hv hu,hc.sum B.supported,B.degree,zero_add]

end Layers

end Septic.Ninety
