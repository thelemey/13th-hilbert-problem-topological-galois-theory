import Septic.CurveIndexPencilDivisor
import Septic.CurveIndexPencilHeights
import Septic.CurveIndexTrinomialField

/-! Записка 04. §§4, 7. Точные дивизоры координат и отсутствие общих нулей. -/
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
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
open Price
variable (B : PencilLayers k j s)
include m B

theorem PencilModel.parameter_zero (hv : v ∈ B.seven) :
    placeOrder v s = 7 := by
  have he : placeOrder v (algebraMap k M 0 - s) = 7 := by
    have hh := m.finite_order (finite_value B.seven_mem hv)
    rw [if_pos rfl] at hh
    exact hh
  rwa [map_zero,zero_sub,placeOrder,v.map_neg] at he

theorem PencilModel.section_order (w : Point k M) (i : Label) :
    placeOrder w.val (lifted j z i) + B.hyperplane w.val =
      if w.val ∈ B.poles ∧ w.val (z i) ≤ 1 then 1 else 0 := by
  have hr := pencil_at m.roots i
  have hn := m.ne
  unfold PencilLayers.hyperplane lifted
  by_cases hv : w.val ∈ B.seven
  · have hp := disjoint_left.mp B.separate hv
    have hs := m.parameter_zero B hv
    have he : placeOrder w.val (z i) = 1 :=
      hr.finite_zero m.shape (finite_value B.seven_mem hv) hs
    rw [if_pos hv,if_neg (fun h : w.val ∈ B.poles ∧ w.val (z i) ≤ 1 => hp h.1)]
    rcases m.shape with rfl|rfl
    · simp [liftMark,he]
    have hl := hr.lift_order w.val hn
    rw [if_neg (by decide : 2 ≠ 1)]
    omega
  rw [if_neg hv]
  by_cases hp : w.val ∈ B.poles
  · have ht := ((B.poles_mem _).mp hp).2
    have hs := (order_neg _ hn).mp ht
    rw [if_pos hp,hr.pole_heights m.shape hs (m.pole_order w.property ht)]
    simp only [hp,true_and,← not_lt]
    split_ifs <;> first | rfl | contradiction
  have hu : w.val s = 1 := le_antisymm
    (le_of_not_gt fun h => hp ((B.poles_mem _).mpr ⟨w.property,order_of_pole _ h⟩))
    (le_of_not_gt fun h => hv (B.zero_iff.mpr ⟨w.property,h⟩))
  obtain ⟨a,ha⟩ := value_exists (w:=w) m.fields.1 hu.le
  have he := hr.finite_unit m.shape ha hu
  rw [if_neg hp,if_neg (fun h : w.val ∈ B.poles ∧ w.val (z i) ≤ 1 => hp h.1),add_zero]
  rcases m.shape with rfl|rfl
  · simpa only [liftMark,if_true] using he
  have hl := hr.lift_order w.val hn
  rw [order_of_unit _ hu,he] at hl
  omega

theorem PencilModel.no_base (w : Point k M) :
    ∃ i, placeOrder w.val (lifted j z i) + B.hyperplane w.val = 0 := by
  by_cases hp : w.val ∈ B.poles
  · have hs := (order_neg _ m.ne).mp ((B.poles_mem _).mp hp).2
    have hc := (pencil_pole_count m.shape m.roots hs).1
    have hj := m.shape
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_eq (by omega : 0 < 7-j) hc.symm)
    exact ⟨i,by rw [m.section_order B,if_neg (fun h => (mem_filter.mp hi).2.not_ge h.2)]⟩
  exact ⟨0,by rw [m.section_order B,if_neg (fun h : w.val ∈ B.poles ∧ w.val (z 0) ≤ 1 => hp h.1)]⟩

end Septic.CurveIndex
