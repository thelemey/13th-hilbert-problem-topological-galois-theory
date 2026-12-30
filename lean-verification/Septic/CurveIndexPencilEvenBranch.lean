import Septic.CurveIndexPencilSignOrder
import Septic.PriceBranchLcm

/-! Записка 04. §7. Верхняя граница НОК инерции для подгруппы чётных перестановок. -/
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
include m

def evenBound (j : ℕ) : ℕ := if j = 1 then 21 else 35

theorem PencilModel.even_branch {F : IntermediateField k M} [FiniteDimensional F M]
    (hs : s ∈ F) (hq : evenParameter s z ∈ F) : branchLcm F ∣ evenBound j := by
  obtain ⟨B⟩ := m.layers
  apply branchLcm_dvd.mpr
  intro w
  have he := m.sign_order B w.property
  by_cases ht : w.val ∈ B.two
  · rw [if_pos ht] at he
    exact (inertia_dvd (w:=w) (n:=1) m.fields.1 m.even_ne hq he).trans (one_dvd _)
  rw [if_neg ht] at he
  by_cases hp : w.val ∈ B.poles
  · rw [if_pos hp] at he
    have hh : placeOrder w.val (evenParameter s z)⁻¹ = (↑(if j = 1 then 3 else 5 : ℕ) : ℤ) := by
      rw [inv_order,he];split_ifs <;> decide
    refine (inertia_dvd (w:=w) m.fields.1 (inv_ne_zero m.even_ne) (F.inv_mem hq) hh).trans ?_
    unfold evenBound
    split <;> decide
  have hl : w.val s ≤ 1 := le_of_not_gt fun hh =>
    hp ((B.poles_mem _).mpr ⟨w.property,order_of_pole _ hh⟩)
  obtain ⟨a,ha⟩ := value_exists (w:=w) m.fields.1 hl
  have hc : a ≠ criticalParameter j k := by
    rintro rfl
    apply ht
    apply (B.two_mem _).mpr
    refine ⟨w.property,?_⟩
    rw [← neg_sub,w.val.map_neg]
    exact value_iff.mp ha
  have hn : algebraMap k M a - s ≠ 0 :=
    sub_ne_zero.mpr fun hh => m.trans (hh ▸ isAlgebraic_algebraMap (A:=M) a)
  have ho : placeOrder w.val (algebraMap k M a - s) = (↑(if a = 0 then 7 else 1 : ℕ) : ℤ) := by
    rw [m.finite_order ha,if_neg hc];split <;> rfl
  refine (inertia_dvd (w:=w) m.fields.1 hn (F.sub_mem (F.algebraMap_mem _) hs) ho).trans ?_
  unfold evenBound
  split_ifs <;> decide

end Septic.CurveIndex
